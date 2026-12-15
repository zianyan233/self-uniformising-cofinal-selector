# A self-uniformising cofinal selector on countable ordinals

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
| [TARGET.md](TARGET.md) | Exact published question and overlap audit |
| [REVIEW.md](REVIEW.md) | Adversarial referee audit |
| [Lean](lean/CofinalSelector.lean) · [build log](lean/build.log) | Mathlib-checked core and axiom reports |
| [Python](verification/verify.py) · [replay log](verification/verify.log) | Deterministic exact checks |
| [STATUS.md](STATUS.md) | Gate results and scope |

## Reproduce

From the repository root:

```sh
python3 verification/verify.py
bash lean/check.sh
tectonic paper/main.tex
```

The Lake manifest pins Mathlib. On a fresh checkout, fetch the pinned
build cache from the Lean project directory with
`lake exe cache get` if desired. Use `bash lean/check.sh --update`
only when intentionally updating. The script uses the sprint's shared
lock for Lake build and update commands.

This is a classical existence result, not a decidability result for
the expanded theory. The core formalisation is separate from the
MSO syntax argument in the paper.
