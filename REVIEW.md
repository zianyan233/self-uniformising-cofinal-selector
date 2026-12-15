# Adversarial referee audit

**Verdict:** No unresolved mathematical gap found for the existential
statement in LICS 2026, Open Question 2. This is a local referee pass
using an independent reconstruction and executable checks, not an
external peer-review or publication claim.

1. **Exact target.** The version of record, article p. 30:20, asks
   whether there *exists* a cofinal selector making the expanded logic
   itself closed under uniformisation. In §5.1 the added atom is the
   graph of a partial operation; the choice determines the semantics.
   The argument uses precisely this freedom, not a printing error.
2. **Admissibility and the bit.** Independently start from a strictly
   increasing cofinal omega sequence. Its tail after the first term
   lies strictly above the least input point. The tail, or that point
   followed by the tail, remains a strictly increasing cofinal omega
   sequence. This covers sparse inputs and the case where the original
   sequence omitted the minimum. Empty inputs and inputs with a maximum
   remain outside the domain. Choice is over a set of inputs.
3. **Cut and reset.** Reconstruct each color by following immediate
   predecessors back to the first point with none; infinite descent is
   impossible. The finite distance modulo three satisfies the partition
   rules. Upper truncation does not alter predecessors. An infinite
   terminal remainder would supply an increasing omega sequence starting
   at its least point, contradicting exclusion from the core. Zero,
   finite ordinals, limit ordinals without a last omega block, and finite
   end extensions are covered. The proof never needs to define a pairing
   predicate or the nonlocal positional map n ↦ 2n.
4. **Decode and compatibility.** The data masks recover exactly on
   disjoint tracks. The third color has a later point of that color
   above any point in the core, so the query is eligible even with two
   empty masks. Global successor predecessors are unique, so global and
   local decodes agree. In different ambient ordinals the same query
   set cannot demand two different outputs: one global well-order,
   two global decoding maps and one fixed selector govern every query.
5. **Well-foundedness.** Infinite first-difference binary order with
   absence first would fail: singleton sets at successive integer
   positions form a descending chain. Only the *finite* tail uses
   that comparison. Independently assign each of the other masks its
   ordinal index in the fixed global well-order. The lexicographic
   product of three ordinal-index orders and the finite tail order
   has least elements; equal keys imply identical sets. This argument
   repeats for any fixed finite number of output variables.
6. **No circularity.** The operation is fixed before any formula is
   evaluated. The query itself is given by fixed MSO membership tests;
   only the bit readout calls the added graph predicate. Least-witness
   selection uses the original formula without altering its
   interpretation. Empty fibers stay empty. This proves an existential
   claim; it neither covers every admissible selector nor supplies a
   decision algorithm for the expanded theory.

## Executable cross-checks

The deterministic Python replay checks pair packing, bit readout,
pointwise cofinality witnesses, finite terminal cuts, and selection in
empty/nonempty fibers. Its separate comparator uses tuple ranks, not
the selector routine. Its omega-squared fixture moves through a sequence
of omega blocks. These tests do not replace the infinite proof.

Lean checks cofinal enumeration, admissibility with a cofinal pad, both
answer shapes, decoding, a single selector across admissible pads, and
least-witness selection for arbitrary predicates. The paper supplies
the MSO translation and the ordinal interpretation of the tracks; the
Lean file is not an MSO parser. Initial Lean elaboration failures were
repaired before the locked build. PDF compilation was retried with an
available cached bundle after the default bundle failed.
