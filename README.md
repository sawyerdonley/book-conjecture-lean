# Four-Variable Book Conjecture in Lean 4

This repository reproduces the Lean source of the Zenodo v1.7.0 release. It proves both directions of Conjecture 9 from corrected [arXiv:1312.6490v3](https://arxiv.org/abs/1312.6490v3) for every n ≥ 2 and every real-valued four-element polymatroid. The entry point is **BookConjecture.conjecture9Literal** in [Final.lean](BookConjecture/Final.lean). Its axiom dependencies are propext, Classical.choice and Quot.sound.

- [Published reproducibility archive, v1.7.0](https://doi.org/10.5281/zenodo.25471780) contains the manuscript, Lean source, build logs and certificates.
- [Published investigation and provenance report](https://doi.org/10.5281/zenodo.25470092) documents the research chronology.
- [Contributions and AI-use disclosure](CONTRIBUTIONS.md) records Sawyer Donley's research direction, the roles of Gemini, ChatGPT, Codex and Claude Opus 5.5, and the self-reported nature of the author's review. Independent human expert review and scholarly priority remain open.

## Build

With Git and [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

    shasum -a 256 -c LEAN-SOURCE-SHA256SUMS.txt
    lake exe cache get
    lake build

Lean 4.19.0 and Mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b are pinned by lean-toolchain and lake-manifest.json. Keep these pins when reproducing the release. GitHub Actions checks the published source hashes and builds the library on pushes and pull requests. Follow the published archive's REBUILD.md for the extended checks and see the [statement-equivalence audit](audit/statement-equivalence.md) for the comparison with the paper.

## Citation and licensing

Use [CITATION.cff](CITATION.cff) to cite the versioned Zenodo release. Code is under [Apache-2.0](LICENSE). Supporting documentation, logs, certificates and data are under [CC BY 4.0](LICENSE-docs). See [NOTICE](NOTICE). The manuscript is available in the Zenodo archive under that deposit's separate terms.
