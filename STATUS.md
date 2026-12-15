# Scope

**Answer: yes.** A single cofinal omega-selector makes its own MSO
expansion uniformising on all countable ordinals. This resolves
Colcombet–Rabinovich, [LICS 2026, Open Question 2, p. 30:20](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.30/LIPIcs.LICS.2026.30.html#Thmopenquestion2).

The result is existential in classical set theory. It does not answer the decidability question. Lean covers the cofinal basis, coding, decoding and least-witness lemmas, not the MSO syntax or the entire ordinal interpretation. The exact finite replay is supplementary. No external peer review or priority guarantee is implied.

## Verification

[Lean 4.33.1](lean/CofinalSelector.lean) with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` passed all seven [axiom queries](lean/build.log). Only `propext`, `Classical.choice` and `Quot.sound` occur. The unformalised part is the MSO syntax and ordinal interpretation, not an additional assumption that the desired uniformiser exists.

[Exact replay](verification/verify.log): 832 pair queries, 18,816 cofinality witnesses, 12,304 tuple comparisons, 165,376 cut-membership tests and 264 fibers.
