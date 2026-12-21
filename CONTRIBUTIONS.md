# Contributions and AI-use disclosure

This file separates the documented role of the human research lead from the mathematical and formal work produced by AI systems. It is based on the dated private checkpoints v1.3.0–v1.6.1 and on the published provenance record, Donley (2026), Zenodo, [doi:10.5281/zenodo.25470092](https://doi.org/10.5281/zenodo.25470092). Where a statement rests only on the research lead's own account, it says so.

## Human research lead: Sawyer Donley

Sawyer Donley is an undergraduate at the University of Dayton, ORCID [0009-0006-1034-4773](https://orcid.org/0009-0006-1034-4773). The affiliation is for identification only and implies no institutional sponsorship.

Documented contributions:

- selected Csirmaz's Conjecture 9 as the problem;
- initiated and directed the investigation;
- commissioned and coordinated the work of each AI system, including derivation, adversarial checking, repair, formalization and independent audit;
- supplied the Gemini report and the preliminary ChatGPT findings;
- specified the requirements for verification, reproducibility, provenance and preservation;
- published the provenance record on Zenodo.

The preserved records attribute the mathematical derivations, the Lean proof and the draft text to the AI systems listed below. They do not show the research lead deriving these. The research lead reports having personally reviewed the manuscript and the formal statement; this review is self-reported, and no separate record of it exists. No independent expert has verified the mathematics.

## AI systems

| System | Role | Evidence |
|---|---|---|
| Google Gemini (model version not recorded) | Produced the original candidate reduction and the conditional-rank arrays. | Original report preserved in the private records, SHA-256 `4e57e0c6fd8950edd52cb604bcf2a3f62b795fd60f1365aa1b008c7dc1976e9f`. Identity and origin as reported by the research lead. |
| OpenAI ChatGPT (model version not recorded) | Ran preliminary coordinate checks and bounded verification. Found that signed Bellman monotonicity fails. | Research lead's contemporaneous report; the original transcript was not preserved. |
| OpenAI Codex (model version not recorded) | Reconstructed and repaired the analytic argument. Checked the elemental transitions and marginal identities. Wrote the exact finite supplement. Started the Lean development (toolchain, definitions, initial modules). Performed the independent v1.6 build, kernel and statement-equivalence audits (`audit/Audit.lean`, `docs/formal-audit.md`, `docs/statement-equivalence.md`). Wrote manuscript drafts v1.4–v1.6. | Checkpoints v1.3.0, v1.4.0, v1.6.0 and v1.6.1 |
| Anthropic Claude Opus 5.5 | Completed the Lean development: count-state constructions, basis reduction, explicit ray books, certificate-based Ingleton cone decomposition, formal proof of Csirmaz's necessity theorem, and the bridges to the published definitions (checkpoint v1.5.0). For this version (v1.7.0) it revised the manuscript's front matter, related work, limitations, disclosures and appendices; checked the references against Crossref and arXiv; wrote `verify_manuscript_identities.py` and `ClaimNames.lean`; reran the clean build, audits and supplement; and assembled these archives. | Checkpoint v1.5.0; this archive; `MANUSCRIPT-CHANGES.md` |

AI systems are not authors. The prior results the work depends on are credited to their authors:

- Csirmaz: the conjecture, the definitions and necessity;
- Matúš: the two-page case;
- Matúš and Studený: the Ingleton cone;
- Dougherty: the corrected second inequality family.

## What has and has not been verified, and by whom

| Check | Performed by | Status |
|---|---|---|
| Lean kernel check of both directions and the definition bridges | Lean 4.19.0 | Done. Clean builds on 21 Dec 2026 (v1.5.0, v1.6.1 audit, this version). |
| Axiom and kernel-dependency audits | Lean scripts written by Claude and by Codex | Done; only the three standard axioms appear. |
| Statement equivalence with Csirmaz's arXiv v3 | Codex (AI) | AI-assisted statement-equivalence audit complete. The research lead self-reports reviewing the formal statement. |
| Analytic proof, Sections 2–8 | Codex, Claude (AI) | AI-assisted analysis and checking. The research lead self-reports reviewing the manuscript. |
| Independent expert review | — | **Not done.** |
| Peer review | — | **Not done.** |
