module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Order

public section

open Set
namespace CofinalSelector

/-- An omega sequence cofinal in the source, with exactly the displayed range. -/
def OmegaCofinal {α : Type*} [LinearOrder α] (X Y : Set α) : Prop :=
  Y ⊆ X ∧ (∀ x ∈ X, ∃ y ∈ Y, x ≤ y) ∧
    ∃ f : ℕ → α, StrictMono f ∧ range f = Y

theorem admissible_basis {α : Type*} [LinearOrder α] {X : Set α}
    (hc : X.Countable) (hn : X.Nonempty) (hu : ∀ x ∈ X, ∃ y ∈ X, x < y) :
    ∃ f : ℕ → α, StrictMono f ∧ (∀ n, f n ∈ X) ∧ (∀ x ∈ X, ∃ n, x ≤ f n) := by
  classical
  let : Countable X := hc.to_subtype
  let : Nonempty X := hn.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let ns (x : X) : X := ⟨(hu x.val x.property).choose, (hu x.val x.property).choose_spec.1⟩
  have hns (x : X) : x < ns x := (hu x.val x.property).choose_spec.2
  let g : ℕ → X := Nat.rec (e 0) (fun n a => ns (max a (e (n+1))))
  have hg0 : ∀ n, e n ≤ g n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact (le_max_right _ _).trans (hns _).le
  refine ⟨fun n => (g n).val, strictMono_nat_of_lt_succ ?_, fun n => (g n).property, ?_⟩
  · intro n
    exact (le_max_left (g n) (e (n+1))).trans_lt (hns _)
  · intro x hx
    obtain ⟨n, hn'⟩ := he ⟨x, hx⟩
    refine ⟨n, ?_⟩
    have hnval : (e n).val = x := congrArg Subtype.val hn'
    have hgval : (e n).val ≤ (g n).val := hg0 n
    rwa [hnval] at hgval

/-- A strictly cofinal pad makes every intermediate subset eligible. -/
theorem eligible_from_pad {α : Type*} [LinearOrder α] {C pad X : Set α}
    (hc : C.Countable) (hpad : pad.Nonempty) (hpx : pad ⊆ X) (hxc : X ⊆ C)
    (hcof : ∀ x ∈ C, ∃ y ∈ pad, x < y) :
    ∃ Y, OmegaCofinal X Y := by
  have hX : ∀ x ∈ X, ∃ y ∈ X, x < y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcof x (hxc hx)
    exact ⟨y, hpx hy, hxy⟩
  obtain ⟨f, hmono, hm, hf⟩ := admissible_basis (hc.mono hxc) (hpad.mono hpx) hX
  refine ⟨range f, ?_, ?_, f, hmono, rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact hm n
  · intro x hx
    obtain ⟨n, hxn⟩ := hf x hx
    exact ⟨f n, ⟨n, rfl⟩, hxn⟩

/-- Both bits can be transmitted by an admissible answer: include or omit the least point. -/
theorem two_answers {α : Type*} [LinearOrder α] {X : Set α} {a : α}
    (ha : IsLeast X a) (h : ∃ Y, OmegaCofinal X Y) (b : Prop) :
    ∃ Y, OmegaCofinal X Y ∧ (a ∈ Y ↔ b) := by
  classical
  obtain ⟨Y, hsub, hcof, f, hf, rfl⟩ := h
  let g : ℕ → α := fun n => f (n+1)
  have hg : StrictMono g := fun _ _ hab => hf (Nat.succ_lt_succ hab)
  have hX (n : ℕ) : f n ∈ X := hsub ⟨n, rfl⟩
  have hat (n : ℕ) : a < g n :=
    (ha.2 (hX 0)).trans_lt (hf (Nat.zero_lt_succ n))
  have ht : range g ⊆ X := by
    rintro _ ⟨n, rfl⟩
    exact hX _
  have htcof : ∀ x ∈ X, ∃ y ∈ range g, x ≤ y := by
    intro x hx
    obtain ⟨_, ⟨n, rfl⟩, hx'⟩ := hcof x hx
    exact ⟨g n, ⟨n, rfl⟩, hx'.trans (hf (Nat.lt_succ_self n)).le⟩
  by_cases hb : b
  · let k : ℕ → α := Nat.rec a (fun n _ => g n)
    have hk : StrictMono k := by
      apply strictMono_nat_of_lt_succ
      intro n
      cases n with
      | zero => exact hat 0
      | succ n => exact hg (Nat.lt_succ_self n)
    refine ⟨range k, ⟨?_, ?_, k, hk, rfl⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact ha.1
      | succ n => exact hX _
    · intro x hx
      obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := htcof x hx
      exact ⟨g n, ⟨n+1, rfl⟩, hxn⟩
    · exact ⟨fun _ => hb, fun _ => ⟨0, rfl⟩⟩
  · refine ⟨range g, ⟨ht, htcof, g, hg, rfl⟩, ?_⟩
    constructor
    · rintro ⟨n, hn⟩
      exact ((hat n).ne hn.symm).elim
    · exact fun hfalse => (hb hfalse).elim

/-- Read a pair of set masks from different tracks of one query. -/
def decode {α β : Type*} (e : β ↪ α) (X : Set α) : Set β := e ⁻¹' X

def encode {α β : Type*} (e₀ e₁ : β ↪ α) (pad : Set α) (A B : Set β) : Set α :=
  (e₀ '' A ∪ e₁ '' B) ∪ pad

theorem decodes {α β : Type*} (e₀ e₁ : β ↪ α) (pad : Set α) (A B : Set β)
    (hd : Disjoint (range e₀) (range e₁))
    (h₀ : Disjoint (range e₀) pad) (h₁ : Disjoint (range e₁) pad) :
    decode e₀ (encode e₀ e₁ pad A B) = A ∧ decode e₁ (encode e₀ e₁ pad A B) = B := by
  constructor
  · ext x
    change (e₀ x ∈ (e₀ '' A ∪ e₁ '' B) ∪ pad) ↔ x ∈ A
    constructor
    · rintro ((⟨y, hy, hxy⟩ | ⟨y, _, hxy⟩) | hp)
      · exact e₀.injective hxy ▸ hy
      · exact (Set.disjoint_left.mp hd ⟨x, rfl⟩ ⟨y, hxy⟩).elim
      · exact (Set.disjoint_left.mp h₀ ⟨x, rfl⟩ hp).elim
    · exact fun hx => Or.inl (Or.inl ⟨x, hx, rfl⟩)
  · ext x
    change (e₁ x ∈ (e₀ '' A ∪ e₁ '' B) ∪ pad) ↔ x ∈ B
    constructor
    · rintro ((⟨y, _, hxy⟩ | ⟨y, hy, hxy⟩) | hp)
      · exact (Set.disjoint_left.mp hd ⟨y, hxy⟩ ⟨x, rfl⟩).elim
      · exact e₁.injective hxy ▸ hy
      · exact (Set.disjoint_left.mp h₁ ⟨x, rfl⟩ hp).elim
    · exact fun hx => Or.inl (Or.inr ⟨x, hx, rfl⟩)

/-- A genuine partial selector relation acting on subsets of one ambient order. -/
def AdmissibleGraph {α : Type*} [LinearOrder α] (U : Set α → Set α → Prop) : Prop :=
  (∀ X Y, U X Y → OmegaCofinal X Y) ∧
  ∀ X, (∃ Y, OmegaCofinal X Y) → ∃! Y, U X Y

theorem selector_carries_bit {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (bit : Set α → Prop) :
    ∃ U, AdmissibleGraph U ∧
      ∀ X, (∃ Y, OmegaCofinal X Y) →
        ((∃ a Y, IsLeast X a ∧ U X Y ∧ a ∈ Y) ↔ bit X) := by
  classical
  have nonempty_x (X : Set α) (h : ∃ Y, OmegaCofinal X Y) : X.Nonempty := by
    obtain ⟨_, hs, _, f, _, rfl⟩ := h
    exact ⟨f 0, hs ⟨0, rfl⟩⟩
  let a (X : Set α) (h : ∃ Y, OmegaCofinal X Y) :=
    WellFounded.min wellFounded_lt X (nonempty_x X h)
  have ha (X : Set α) (h : ∃ Y, OmegaCofinal X Y) : IsLeast X (a X h) :=
    ⟨WellFounded.min_mem _ _ _, fun _ hx => wellFounded_lt.min_le hx⟩
  let ans (X : Set α) (h : ∃ Y, OmegaCofinal X Y) := (two_answers (ha X h) h (bit X)).choose
  have hs (X : Set α) (h : ∃ Y, OmegaCofinal X Y) :=
    (two_answers (ha X h) h (bit X)).choose_spec
  let U (X Y : Set α) : Prop := ∃ h : (∃ Z, OmegaCofinal X Z), Y = ans X h
  refine ⟨U, ⟨?_, ?_⟩, ?_⟩
  · rintro X _ ⟨h, rfl⟩
    exact (hs X h).1
  · intro X h
    exact ⟨ans X h, ⟨h, rfl⟩, fun _ ⟨_, heq⟩ => heq⟩
  · intro X h
    constructor
    · rintro ⟨a', _, ha', ⟨h', rfl⟩, hamem⟩
      have he : a' = a X h' := le_antisymm (ha'.2 (ha X h').1) ((ha X h').2 ha'.1)
      have ht : a X h' ∈ ans X h' := he ▸ hamem
      exact (hs X h').2.mp ht
    · intro hb
      exact ⟨a X h, ans X h, ha X h, ⟨h, rfl⟩, (hs X h).2.mpr hb⟩

/-- The same U works for all admissible pads, including those from different cuts. -/
theorem well_order_from_selector {α β : Type*} [LinearOrder α] [WellFoundedLT α]
    (e₀ e₁ : β ↪ α) (hd : Disjoint (range e₀) (range e₁)) :
    ∃ U, AdmissibleGraph U ∧ ∀ pad A B,
      Disjoint (range e₀) pad → Disjoint (range e₁) pad →
      (∃ Y, OmegaCofinal (encode e₀ e₁ pad A B) Y) →
      ((∃ a Y, IsLeast (encode e₀ e₁ pad A B) a ∧
        U (encode e₀ e₁ pad A B) Y ∧ a ∈ Y) ↔ WellOrderingRel A B) := by
  obtain ⟨U, hU, hn⟩ := selector_carries_bit
    (fun X => WellOrderingRel (decode e₀ X) (decode e₁ X))
  refine ⟨U, hU, fun pad A B h₀ h₁ hcode => (hn _ hcode).trans ?_⟩
  obtain ⟨he₀, he₁⟩ := decodes e₀ e₁ pad A B hd h₀ h₁
  rw [he₀, he₁]

def First {β : Type*} (r : β → β → Prop) {γ : Type*}
    (φ : γ → β → Prop) (x : γ) (y : β) : Prop :=
  φ x y ∧ ∀ z, φ x z → ¬ r z y

theorem least_witness_uniformises {β γ : Type*} {r : β → β → Prop}
    [IsWellOrder β r] (φ : γ → β → Prop) (x : γ) :
    ((∃ y, φ x y) ↔ ∃! y, First r φ x y) ∧ ∀ y, First r φ x y → φ x y := by
  refine ⟨⟨fun h => ?_, fun ⟨y, hy, _⟩ => ⟨y, hy.1⟩⟩, fun _ hy => hy.1⟩
  let S : Set β := {y | φ x y}
  have hs : S.Nonempty := h
  let w := WellFounded.min (IsWellFounded.wf (r := r)) S hs
  have hw : First r φ x w :=
    ⟨WellFounded.min_mem (IsWellFounded.wf (r := r)) S hs,
      fun _ hz => WellFounded.not_lt_min (IsWellFounded.wf (r := r)) S hz⟩
  refine ⟨w, hw, fun z hz => ?_⟩
  rcases trichotomous_of r z w with hzw | he | hwz
  · exact (hw.2 z hz.1 hzw).elim
  · exact he
  · exact (hz.2 w hw.1 hwz).elim









end CofinalSelector

#print axioms CofinalSelector.admissible_basis
#print axioms CofinalSelector.eligible_from_pad
#print axioms CofinalSelector.two_answers
#print axioms CofinalSelector.decodes
#print axioms CofinalSelector.selector_carries_bit
#print axioms CofinalSelector.well_order_from_selector
#print axioms CofinalSelector.least_witness_uniformises
