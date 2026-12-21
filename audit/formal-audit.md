# Independent formal verification

**Verdict: verified with qualifications.** The literal theorem matches the corrected Conjecture 9 and the kernel verifies both directions. Independent human review, scholarly priority and public release authorization remain pending.

## Clean reproduction

The SHA-256 and all 57 entries of the archived v1.5.0 Lean checkpoint verified. I extracted it into a separate directory and started without a project build cache. I reused compiled dependencies from the pinned local package cache, checked all nine Git revisions and confirmed tracked source cleanliness. The pinned Lean and Lake report Lean 4.19.0, commit 6caaee842e94, on Darwin ARM64. Mathlib is c44e0c8ee63ca166450922a373c7409c5d26b00b. The build recompiled all 31 project modules from source in 267.76 seconds with exit 0. It used precompiled Mathlib dependencies. The unmodified archive's standard audit and the new independent audit both exited 0.

See the [repository reproduction guide](../README.md) for independently rerunning the build and audits with the pinned dependencies.

## Kernel dependency results

| Theorem | Reachable declarations | Project declarations |
|---|---:|---:|
| bookSufficiency | 8,724 | 901 |
| publishedNecessity | 7,301 | 205 |
| conjecture9 | 8,881 | 1,018 |
| conjecture9Original | 8,929 | 1,056 |
| conjecture9Literal | 8,964 | 1,084 |
| Cone.cone_theorem | 6,731 | 144 |
| ingletonRegionBooks | 8,144 | 548 |
| ray_books | 7,490 | 352 |
| Union over all 1,106 project theorems | 9,207 | 1,322 |

Every row reaches exactly **propext**, **Classical.choice** and **Quot.sound**. The new traversal reads both types and values of kernel declarations, follows imported as well as project dependencies and does not filter theorem names. No missing declarations, unsafe dependencies or additional axioms were found. In particular there are no reachable sorryAx, custom postulates or native certificate oracles. The statement audit independently checked that the mathematical hypotheses leave the entire four-variable Shannon cone and all n ≥ 2 in scope. Sufficiency invokes no unproved literature assumptions. The separately proved necessity direction is attributed to Csirmaz. [Statement-equivalence audit](statement-equivalence.md).

The compiler environment does contain 111 project entries with axiom kind among 6,261 project declarations. Each is marked unsafe and independently found as an exact symbol in the fresh C output, 107 specializations and four lifted lambdas. None is reachable from any project theorem. The archived report gives a finer split of all 1,396 kernel-relevant entries and 4,865 compiler-internal entries. [Compiler-symbol check](compiler-symbol-verification.txt).

## Ingleton decomposition and all 35 book witnesses

The formal cone has 15 nonempty subset rank coordinates, 28 elemental Shannon rows and six Ingleton rows. The completeness argument uses a minimum admissible slack ratio to peel a nonnegative real multiple of a ray before descending to a lower face. Integer certificate identities justify the face transitions. The zero faces force all coordinates to zero. The certificates are checked with ordinary kernel reduction. Ray feasibility and linearity give the reverse inclusion. The formal conclusion used here is an explicit nonnegative ray decomposition, with no need to axiomatize representability.

A separate Python implementation reconstructs the 34 rows from subset masks. It checks feasibility, distinct primitive coordinates and exact active-row rank 14 for each of the 35 rays. It also checks all 24 permutations, 76 reachable faces, 859 active peeling branches, 969 edge certificates and 24 leaf certificates, and 15 zero-basis identities. The formal theorem's transitive closure contains every named ray witness. The witness split is 26 spine-saturated pullbacks, six uniform-rank books and three special count-field constructions. The checked rank, polymatroid, additivity and exact marginal properties are general in the page count. The finite ray and certificate list is data for a general proof, and the optional Python check contributes no premise to Lean. [Exact independent cone check](cone-verification.txt).

## Proof assembly

    Bellman, Pascal, chamber coordinates, count-state elemental criterion
      -> Case I/II books, Case III pullback, relabeling and linear summands
    integer cone identities + real slack-ratio elimination
      -> Cone.cone_theorem
    Cone.cone_theorem + all 35 ray_books + nonnegative book closure
      -> ingletonRegionBooks
    chamber books + ingletonRegionBooks -> bookSufficiency
    Csirmaz Lemma 14 + Bellman inequalities + swaps -> publishedNecessity
    bookSufficiency + publishedNecessity -> conjecture9
    conjecture9 + exact book-definition transports
      -> conjecture9Original and conjecture9Literal

The manuscript's independent analytic proof cites the classical cone theorem. Its finite arithmetic complexity and coherent infinite-extension corollaries are analytic results, outside the formal statement audited here.
