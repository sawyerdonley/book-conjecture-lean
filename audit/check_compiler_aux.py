"""Corroborate axiom-kind compiler entries against freshly generated C."""
from collections import Counter
from pathlib import Path
import re
import sys

project, log = map(Path, sys.argv[1:])
source_dir = project / ".lake/build/ir"
sources = {}
names = set()
kinds = Counter()
for line in log.read_text().splitlines():
    if not line.startswith("AUX "):
        continue
    _, module, symbol, flag, name = line.split(maxsplit=4)
    assert name not in names, name
    names.add(name)
    assert flag == "unsafe=true", (name, flag)
    kind = re.search(r"\.(_spec|_elambda)_\d+(?:\.|$)", name)
    assert kind is not None, name
    kinds[kind[1]] += 1
    if module not in sources:
        path = source_dir.joinpath(*module.split(".")).with_suffix(".c")
        sources[module] = path.read_text()
    assert re.search(r"\b" + re.escape(symbol) + r"\s*\(", sources[module]), symbol

assert kinds == {"_spec": 107, "_elambda": 4}, kinds
print("111 distinct unsafe compiler entries found in generated C:")
print(f"{kinds['_spec']} specializations, {kinds['_elambda']} lifted lambdas")
