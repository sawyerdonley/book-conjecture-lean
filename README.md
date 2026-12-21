# Four-Variable Book Conjecture — Lean 4 release candidate

This development proves Csirmaz's [Conjecture 9 in corrected arXiv v3](https://arxiv.org/pdf/1312.6490v3) for every natural number n ≥ 2 and every real-valued polymatroid on a four-element base. It also constructs symmetric witnesses. The direct entry point is **BookConjecture.conjecture9Literal** in BookConjecture/Final.lean. The standalone directions are **BookConjecture.bookSufficiency** and **BookConjecture.publishedNecessity**.

## Reproduce

Use macOS or Linux with Git and [Elan](https://github.com/leanprover/elan), plus Python 3.11 or later for the optional independent scripts. Allow roughly 6 GB for dependencies and cached builds. From this directory:

    lean --version
    lake --version
    lake exe cache get
    python3 audit/check_pins.py
    lake build -v > build.log 2>&1
    lake env lean audit/Audit.lean > audit.log 2>&1
    lake env lean audit/StatementsAndAxioms.lean > statements.log 2>&1
    python3 audit/audit_cone.py .
    python3 audit/check_compiler_aux.py . audit.log

Stop on any nonzero exit. Elan selects Lean **v4.19.0**. Mathlib is pinned at **c44e0c8ee63ca166450922a373c7409c5d26b00b** and all transitive checkout revisions are in lake-manifest.json. Keep that file intact and omit the update command. If the cache is unavailable, lake build can build the pinned dependencies from source. The independent audit used a fresh project build with verified pinned dependency caches and completed in about 4½ minutes on Apple silicon.

Expected results are a successful build of 31 project modules, **propext**, **Classical.choice** and **Quot.sound** as the only axioms of the headline theorems, and no reachable unsafe or nonstandard axiom declarations. The independent audit checks all 1,106 project theorem roots. The StatementsAndAxioms.lean audit prints the expanded statements and the longer per-declaration report. The independent Python cone audit reconstructs all 34 rows, checks all 35 extreme rays and all 969 edge and 24 zero-face certificates. The Lean proof checks its own certificates with ordinary Lean reduction.

Optional generator reproduction in a scratch directory:

    mkdir regen
    cp tools/ingleton/*.py regen/
    cd regen
    python3 cone.py && python3 faces.py && python3 gendata.py && python3 gen.py
    python3 raycls.py && python3 genbooks.py

These scripts produce the certificate and ray-code fragments. They are independent of the formal build.

## Credits and release status

Csirmaz formulated the conjecture and proved necessity. Dougherty corrected the second inequality family. Matúš established the two-page case. Matúš and Studený established the underlying Ingleton cone theorem. A [separate public CSlib Frontier development](https://www.cslib.io/cslib-frontier/CslibFrontier/Probability/IngletonConeFour.html) formalizes the classical cone result.

Sawyer Donley selected the problem and directed the research. Gemini generated the original candidate constructions. ChatGPT supplied preliminary diagnostics. Codex repaired the analytic proof, started the formalization and independently audited the completed development. Claude Opus 5.5 completed the formal proof, including the cone certificates and ray witnesses. See the manuscript for the fuller contribution record.

This private candidate has no public release authorization. The licensing decision is pending.

The [contribution record](CONTRIBUTIONS.md), [literal statement audit](audit/statement-equivalence.md) and [independent dependency audit summary](audit/formal-audit.md) describe this private version. Identifiers for the provenance record and mathematical preprint are pending.
