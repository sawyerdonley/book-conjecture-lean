"""Independent integer/rational checks of the archived cone and face data."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
import re
import sys

project = Path(sys.argv[1]) / "BookConjecture"
cone = (project / "IngletonCone.lean").read_text()
faces = (project / "IngletonFaces.lean").read_text()
books = (project / "IngletonBooks.lean").read_text()


def table(name):
    value = cone.split(f"def {name} :", 1)[1].split(":=", 1)[1].split("\ndef ", 1)[0]
    return literal_eval(value.split("\n\n", 1)[0].strip())


def row(*terms):
    result = [0] * 15
    for mask, factor in terms:
        if mask:
            result[mask - 1] += factor
    return tuple(result)


def cmi(i, j, k):
    return row((i | k, 1), (j | k, 1), (i | j | k, -1), (k, -1))


def ingleton(a, b, c, d):
    return tuple(-x + y + z + w for x, y, z, w in zip(
        cmi(a, b, 0), cmi(a, b, c), cmi(a, b, d), cmi(c, d, 0)
    ))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def exact_rank(rows):
    basis = {}
    for row_ in rows:
        v = list(map(Fraction, row_))
        for k, b_ in sorted(basis.items()):
            if v[k]:
                v = [x - v[k] * y for x, y in zip(v, b_)]
        pivot = next((k for k, x in enumerate(v) if x), None)
        if pivot is not None:
            basis[pivot] = [x / v[pivot] for x in v]
    return len(basis)


A = list(map(tuple, table("formsL")))
R = list(map(tuple, table("raysL")))
P, FP, RP, inv = map(table, ("permL", "fpL", "rpL", "invL"))
bits = (1, 2, 4, 8)
shannon = [row((15, 1), (15 ^ i, -1)) for i in bits]
shannon += [cmi(i, j, k) for i, j in combinations(bits, 2)
            for k in range(16) if k & (i | j) == 0]
ingletons = {ingleton(*p) for p in permutations(bits)}
assert len(ingletons) == 6
assert Counter(A[:28]) == Counter(shannon) and set(A[28:]) == ingletons
assert len(A) == len(set(A)) == 34 and exact_rank(A) == 15
assert len(R) == len(set(R)) == 35
for j, r in enumerate(R):
    assert len(r) == 15 and gcd(*r) == 1
    slacks = [dot(a, r) for a in A]
    assert min(slacks) >= 0, j
    assert exact_rank([a for a, s in zip(A, slacks) if not s]) == 14, j
print("28 Shannon + 6 Ingleton rows match reconstructed formulas; all 35 primitive rays feasible and extreme (active rank 14).")

assert len(set(map(tuple, P))) == 24
expected_perms = {
    tuple(sum(p[i] for i in range(4) if mask & bits[i]) - 1 for mask in range(1, 16))
    for p in permutations(bits)
}
assert set(map(tuple, P)) == expected_perms
for s, p in enumerate(P):
    assert all(P[inv[s]][i] == p.index(i) for i in range(15))
    assert sorted(FP[s]) == list(range(34)) and sorted(RP[s]) == list(range(35))
    assert all(all(A[j][i] == A[FP[s][j]][p[i]] for i in range(15)) for j in range(34))
    assert all(tuple(r[i] for i in p) == R[RP[s][j]] for j, r in enumerate(R))
print("24 relabelings, inverse maps, row actions, and ray actions checked.")

header = re.compile(r"^theorem face(\d+) :.*?\(\[([^\]]*)\]", re.M)
blocks = list(header.finditer(faces))
assert [int(m[1]) for m in blocks] == list(range(76))
zero_sets = [set(literal_eval("[" + m[2] + "]")) for m in blocks]
assert not zero_sets[-1]
certs = edge_count = zero_count = zero_certs = 0
edges = {i: set() for i in range(76)}


def vector(combo):
    return tuple(sum(v * A[j][i] for j, v in combo) for i in range(15))


def check_certs(items, S):
    for t, (den, pos, z) in items:
        assert 0 <= t < 34 and den > 0
        assert all(0 <= j < 34 and v >= 0 for j, v in pos)
        assert all(j in S for j, _ in z)
        assert tuple(den * a + b for a, b in zip(A[t], vector(pos))) == vector(z), (i, t, den, pos, z, S)
    return {t for t, _ in items}


for i, match in enumerate(blocks):
    body = faces[match.end():blocks[i + 1].start() if i < 75 else len(faces)]
    Z = zero_sets[i]
    if "face_zero_of" in body:
        zero_count += 1
        m = re.search(r"face_zero_of (\[.+?\]) \(by decide\)", body)
        vectors = literal_eval(m[1])
        assert {j for j, _ in vectors} == set(range(15))
        for j, combo in vectors:
            assert vector(combo) == tuple(int(k == j) for k in range(15))
        m = re.search(r"all_zero_of (\[[^\]]*\]) (\[.+?\]) \(by decide\)", body)
        S, items = map(literal_eval, m.groups())
        assert set(S) == Z and Z | check_certs(items, Z) == set(range(34))
        zero_certs += len(items)
        continue
    m = re.search(r"peel_face (\[[^\]]*\]) (\d+).*?⟨(\d+), by norm_num, by decide⟩", body)
    S, ray, witness = literal_eval(m[1]), int(m[2]), int(m[3])
    assert set(S) == Z and all(dot(A[j], R[ray]) == 0 for j in Z)
    assert dot(A[witness], R[ray]) > 0
    branches = re.findall(r"^    · exact (.*)$", body, re.M)
    assert len(branches) == 34
    for k, branch in enumerate(branches):
        if branch in ("absurd hkpos (by decide)", "absurd hkpos (by decide))"):
            assert not dot(A[k], R[ray]) > 0
            continue
        match_edge = re.fullmatch(r"edge (\d+) (\[[^\]]*\]) (\[[^\]]*\]) (\[.*\]) \(by decide\) face(\d+) y hy hS\)?", branch)
        s, target = int(match_edge[1]), int(match_edge[5])
        S, T, items = map(literal_eval, match_edge.groups()[1:4])
        assert set(S) == Z | {k} and set(T) == zero_sets[target] and target < i
        derived = check_certs([(FP[s][j], cert) for j, cert in items], set(S))
        assert {FP[s][j] for j in T} <= set(S) | derived
        edges[i].add(target)
        certs += len(items)
        edge_count += 1
assert certs == 969 and zero_count == 1 and zero_certs == 24
assert edge_count == 859
reachable, todo = set(), [75]
while todo:
    i = todo.pop()
    if i not in reachable:
        reachable.add(i)
        todo.extend(edges[i])
assert len(reachable) == 76
assert [int(i) for i in re.findall(r"^lemma ray_book_(\d+) :", books, re.M)] == list(range(35))
assert [int(i) for i in re.findall(r"^  · exact ray_book_(\d+)$", books, re.M)] == list(range(35))
print(f"{len(blocks)} reachable faces, {edge_count} active peeling branches, {certs} edge certificates + {zero_certs} zero-face certificates, 15 zero-basis identities, 35 book branches.")
