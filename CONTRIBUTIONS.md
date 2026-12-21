# Contributions and provenance

**Sawyer Donley** originated and directed the investigation, selected the conjecture, coordinated the independent AI workflows, supplied diagnostic results and commissioned adversarial checking. He oversaw formalization, packaging and reproducibility. The CITATION.cff entry credits the research director and steward of this artifact. The author line for the mathematical manuscript is pending.

**AI use.** Google Gemini produced the first candidate construction. OpenAI ChatGPT supplied preliminary audit results and a counterexample to the signed Bellman monotonicity argument. OpenAI Codex repaired and reconstructed the analytic argument, initiated the Lean project, and independently rebuilt and audited the completed proof. Anthropic Claude Opus 5.5 completed the formalization, including the case analysis, cone certificate argument, ray books, necessity and literal statement bridges. These contributions include substantive mathematical derivations and formal code.

**Prior work.** László Csirmaz posed the conjecture and proved necessity. The manuscript also credits Dougherty's correction, Matúš's two-page case, Matúš–Studený's cone theorem, and the independently public CSlib Frontier cone formalization. [Original paper](https://arxiv.org/abs/1312.6490v3) · [CSlib cone](https://www.cslib.io/cslib-frontier/CslibFrontier/Probability/IngletonConeFour.html)

**Version.** Proof files match the archived v1.5.0 Lean source as packaged in the v1.6.1 independent release audit. The independent audit rebuilt 31 project modules and traversed 1,106 theorem roots. The only axioms reached were propext, Classical.choice and Quot.sound. The report is in audit/formal-audit.md. The repository holds no journal submission or final authorship determination.

**Research record and preprint.** Zenodo and arXiv identifiers will be linked here when they exist and release is approved.
