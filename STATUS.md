STATUS: SOLVED

**Answer: yes.** A single cofinal omega-selector makes its own MSO
expansion uniformising on all countable ordinals. This resolves
Colcombet–Rabinovich, [LICS 2026, Open Question 2, p. 30:20](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.30/LIPIcs.LICS.2026.30.html#Thmopenquestion2).

- **Target:** checked the published statement, the supplied 122-entry
  inventory, the six listed exclusions, and visible lane records. No
  prior resolution found in the public search through 15 December 2026;
  this does not cover unpublished work or future dates.
- **Proof:** [PDF](paper/main.pdf) and [LaTeX](paper/main.tex). The PDF
  was reopened, text-extracted, and both pages were rendered and inspected.
- **Referee audit:** [REVIEW.md](REVIEW.md) records an independent
  reconstruction and adversarial checks; no unresolved mathematical gaps
  were identified. No external peer review is claimed.
- **Exact verification:** [Python replay log](verification/verify.log),
  byte-for-byte reproducible on the final rerun.
- **Lean 4 + Mathlib:** [locked build and axiom log](lean/build.log),
  exit 0, no warnings or errors, zero placeholders. Seven core theorem
  audits use only `propext`, `Classical.choice`, and `Quot.sound`.
  The paper, not Lean, contains the MSO-syntax interpretation.
- **Publication:** Nothing pushed, no repository created, no email sent.
