# Hilbert-Series Rigidity and Finite Identification of Reachable Threshold Chambers

Yuchen Ou · Jiangnan University · [ORCID](https://orcid.org/0009-0000-8790-9302)  
Contact: 2148787682@qq.com

**Status:** Research preprint candidate; independent mathematical review and comprehensive priority checking remain pending.

[Read the manuscript (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean formalization](lean/README.md) · [Computational supplement](computations/README.md)

## Main results of the manuscript

The manuscript presents analytic proofs of the following claims for normalized reachable threshold chambers, within the hypotheses stated in the paper:

- The natural Hilbert series determines the chamber up to coordinate permutation, including dummy coordinates.
- The exact finite identification depth without a dimension bound is twice the optimal integer path length.
- The worst-case identification depth in dimension d grows on the order of 2^d.

## Formalization status

| Module | Reported online checks | Scope |
|---|---:|---|
| [Arithmetic and ordered reconstruction](lean/checked/ThresholdOnlineAudit_v2.lean) | 57 | Supporting results |
| [Signed evaluations](lean/checked/ThresholdSignedEvaluation_v4_1.lean) | 38 | Recursive model and noncancellation certificates |
| [Accessibility](lean/checked/ThresholdAccessibility_v5_1.lean) | 26 | Winning-pair path equivalence |
| [Geometry](lean/candidate/ThresholdGeometry_v3.lean) | Pending | Candidate |
| [Reduction](lean/candidate/ThresholdReduction_v6.lean) | Pending for new declarations | Candidate; includes the accessibility module |

The 121 theorem declarations have user-reported standard axiom dependencies with no reported `sorryAx`. The original complete build environments and exact Mathlib revisions were not recorded. These reports have not been independently reproduced in this release. The three main theorems are not fully formalized. See [Lean instructions and limitations](lean/README.md) and [available evidence](lean/evidence/).

## Reproduction

- Compile the self-contained LaTeX source in `paper/` with `pdflatex paper.tex` twice.
- For the Lean sources, see [Lean README](lean/README.md). Check each standalone file separately in a working Mathlib project; a historical toolchain pin is not available.
- For Python requirements, commands and historical output, see [computations README](computations/README.md). The finite checks supplement, but do not replace, general mathematical proofs.
- `SHA256SUMS` records this package's file integrity, not mathematical validity.

## AI assistance and review status

ChatGPT (OpenAI) was used substantively for mathematical exploration, candidate statements and proofs, proof review, counterexamples, code and formalization, literature assistance, and writing. The manuscript contains the detailed disclosure. The AI is not an author. This work is not endorsed or certified by OpenAI. Independent human review and an exhaustive novelty investigation remain incomplete.

## Citation and licensing

See [CITATION.cff](CITATION.cff) for citation metadata. No arXiv identifier has been assigned. No license has been selected for the manuscript or code; the author should decide the applicable terms before public release.
