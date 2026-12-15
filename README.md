# A self-uniformising cofinal selector on countable ordinals

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25225346.svg)](https://doi.org/10.5281/zenodo.25225346)

Yuanhongde Wang · AI-assisted preprint

An affirmative answer to **Open Question 2** of
[Colcombet and Rabinovich, LICS 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.30).
There is one cofinal omega-selector U for which MSO extended by the
graph of U has uniformisation on every countable ordinal.

The choice to include or omit the least input point carries a bit
without changing cofinality or order type. Three successor tracks let
the language use that bit to read a fixed well-order on sets.
Choosing the least witness works even for formulas that already query U.

| Artifact | Contents |
|---|---|
| [Paper](paper/main.pdf) · [TeX](paper/main.tex) | Complete proof |
| [TARGET.md](TARGET.md) | Published question and scope |
| [REVIEW.md](REVIEW.md) | Internal adversarial audit |
| [Lean](lean/CofinalSelector.lean) | Core lemmas and [seven axiom probes](lean/build.log) |
| [Python](verification/verify.py) · [replay log](verification/verify.log) | Deterministic exact checks |
| [STATUS.md](STATUS.md) | Gate results and scope |

## Reproduce

From the repository root:

Use Lean 4.33.1 and the pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 -B verification/verify.py
cd lean
lake exe cache get Mathlib.Data.Set.Countable Mathlib.Order.WellFounded Mathlib.SetTheory.Cardinal.Order
bash verify.sh
```

To regenerate the PDF, run `pdflatex -halt-on-error main.tex` twice in `paper/`. Verify shipped files with `sha256sum -c SHA256SUMS` from the repository root. The seven Lean probes report only standard axioms.

This is a classical existence result, not a decidability result for
the expanded theory. The core formalisation is separate from the
MSO syntax argument in the paper.
