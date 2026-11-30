module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Subsingleton

@[expose] public section

namespace RamseyGroups

universe u v w

/-- Adjacency of indices in a cyclic list of length at least three. -/
abbrev CyclicAdjacent {n : Nat} [NeZero n] (i j : Fin n) : Prop :=
  j = i + 1 ∨ i = j + 1

/-- The properties of the cosets of the vertices of an induced cycle. -/
structure CyclicCosets {G : Type u} {n : Nat} [NeZero n]
    (C : Fin n → Set G) : Prop where
  consecutive : ∀ i, ∃ g, g ∈ C i ∧ g ∈ C (i + 1)
  nonconsecutive : ∀ ⦃i j⦄, i ≠ j → ¬ CyclicAdjacent i j →
    (C i ∩ C j).Subsingleton

/-- The short coset-cycle axiom supplies a common element of some consecutive
triple of cosets in a cyclic sequence with intersecting neighbours. -/
def HasCosetContractions {G : Type u} (family : Set (Set G)) (d : Nat) : Prop :=
  ∀ (n : Nat) [NeZero n], 3 ≤ n → n ≤ d → ∀ C : Fin n → Set G,
    (∀ i, C i ∈ family) → (∀ i, ∃ g, g ∈ C i ∧ g ∈ C (i + 1)) →
    ∃ i g, g ∈ C i ∧ g ∈ C (i + 1) ∧ g ∈ C (i + 1 + 1)

private theorem CyclicCosets.rotate {G : Type u} {n : Nat} [NeZero n]
    {C : Fin n → Set G} (hC : CyclicCosets C) (a : Fin n) :
    CyclicCosets (fun i => C (a + i)) := by
  constructor
  · intro i
    simpa [add_assoc] using hC.consecutive (a + i)
  · intro i j hne hn
    apply hC.nonconsecutive (fun h => hne (add_left_cancel h))
    rintro (h | h)
    · exact hn (Or.inl (add_left_cancel (by simpa only [add_assoc] using h)))
    · exact hn (Or.inr (add_left_cancel (by simpa only [add_assoc] using h)))

private theorem common_of_three {G : Type u} {d : Nat} (hd : 3 ≤ d)
    {family : Set (Set G)} (hF : HasCosetContractions family d)
    {C : Fin 3 → Set G} (hmem : ∀ i, C i ∈ family) (hC : CyclicCosets C) :
    ∃ g, ∀ i, g ∈ C i := by
  obtain ⟨i, g, hi, hj, hk⟩ := hF 3 (by decide) hd C hmem hC.consecutive
  refine ⟨g, fun j => ?_⟩
  have hall : ∀ p q : Fin 3, q = p ∨ q = p + 1 ∨ q = p + 1 + 1 := by decide
  obtain (rfl | rfl | rfl) := hall i j
  · exact hi
  · exact hj
  · exact hk

/-- Delete the middle coset of a common consecutive triple, then reinsert it
by uniqueness of the common element of the former outer pair. -/
private theorem common_of_delete_middle {G : Type u} {m n : Nat} [NeZero m] [NeZero n]
    {family : Set (Set G)} (skip : Fin m → Fin n)
    (hinj : Function.Injective skip)
    (hstep : ∀ i, skip (i + 1) = skip i + 1 ∨ skip i = 0 ∧ skip (i + 1) = 2)
    (hgap : ∀ i j, ¬ CyclicAdjacent i j → ¬ CyclicAdjacent (skip i) (skip j))
    (hcover : ∀ i, i = 1 ∨ ∃ j, skip j = i)
    (hfirst : ∃ i, skip i = 0) (hthird : ∃ i, skip i = 2)
    (hne : (0 : Fin n) ≠ 2) (h02 : ¬ CyclicAdjacent (0 : Fin n) 2)
    (hcommon : ∀ D : Fin m → Set G, (∀ i, D i ∈ family) →
      CyclicCosets D → ∃ g, ∀ i, g ∈ D i)
    {C : Fin n → Set G} (hmem : ∀ i, C i ∈ family) (hC : CyclicCosets C)
    (a : Fin n) (w : G) (h₀ : w ∈ C a) (h₁ : w ∈ C (a + 1))
    (h₂ : w ∈ C (a + 1 + 1)) : ∃ g, ∀ i, g ∈ C i := by
  let D : Fin n → Set G := fun i => C (a + i)
  have hD : CyclicCosets D := hC.rotate a
  have hw₀ : w ∈ D 0 := by simpa [D] using h₀
  have hw₁ : w ∈ D 1 := h₁
  have h12 : (1 : Fin n) + 1 = 2 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, ← Nat.add_mod]
  have hw₂ : w ∈ D 2 := by simpa only [D, add_assoc, h12] using h₂
  have hshort : CyclicCosets (D ∘ skip) := by
    constructor
    · intro i
      rcases hstep i with hs | ⟨hleft, hright⟩
      · simpa only [Function.comp_def, hs] using hD.consecutive (skip i)
      · exact ⟨w, by simpa only [Function.comp_def, hleft] using hw₀,
          by simpa only [Function.comp_def, hright] using hw₂⟩
    · intro i j hij hnc
      exact hD.nonconsecutive (fun e => hij (hinj e)) (hgap i j hnc)
  obtain ⟨g, hg⟩ := hcommon (D ∘ skip) (fun i => hmem (a + skip i)) hshort
  obtain ⟨i₀, hi₀⟩ := hfirst
  obtain ⟨i₂, hi₂⟩ := hthird
  have hg₀ : g ∈ D 0 := by simpa only [Function.comp_def, hi₀] using hg i₀
  have hg₂ : g ∈ D 2 := by simpa only [Function.comp_def, hi₂] using hg i₂
  have gw : g = w := hD.nonconsecutive hne h02 ⟨hg₀, hg₂⟩ ⟨hw₀, hw₂⟩
  have allD (i : Fin n) : g ∈ D i := by
    rcases hcover i with rfl | ⟨j, rfl⟩
    · exact gw ▸ hw₁
    · exact hg j
  refine ⟨g, fun i => ?_⟩
  have he : a + (i - a) = i := by rw [add_comm a, sub_add_cancel]
  simpa only [D, he] using allD (i - a)

/-- Four consecutive cosets with at most singleton diagonal intersections
have a common position, given three- and four-cycle contractions. -/
theorem common_of_four_cosets {G : Type u} {d : Nat} (hd : 4 ≤ d)
    {family : Set (Set G)} (hF : HasCosetContractions family d)
    {C : Fin 4 → Set G} (hmem : ∀ i, C i ∈ family) (hC : CyclicCosets C) :
    ∃ g, ∀ i, g ∈ C i := by
  obtain ⟨a, w, h₀, h₁, h₂⟩ := hF 4 (by decide) hd C hmem hC.consecutive
  exact common_of_delete_middle (fun i : Fin 3 => (1 : Fin 4).succAbove i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun D hD hc => common_of_three (by omega) hF hD hc)
    hmem hC a w h₀ h₁ h₂

/-- Five consecutive cosets with at most singleton diagonal intersections
have a common position, given three- through five-cycle contractions. -/
theorem common_of_five_cosets {G : Type u} {d : Nat} (hd : 5 ≤ d)
    {family : Set (Set G)} (hF : HasCosetContractions family d)
    {C : Fin 5 → Set G} (hmem : ∀ i, C i ∈ family) (hC : CyclicCosets C) :
    ∃ g, ∀ i, g ∈ C i := by
  obtain ⟨a, w, h₀, h₁, h₂⟩ := hF 5 (by decide) hd C hmem hC.consecutive
  exact common_of_delete_middle (fun i : Fin 4 => (1 : Fin 5).succAbove i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun D hD hc => common_of_four_cosets (by omega) hF hD hc)
    hmem hC a w h₀ h₁ h₂

/-- Local geometry of a full coset picture. At each position, the lifts give an
induced copy of the base. Two distinct nonadjacent lifted vertices can share at
most one position. -/
structure CosetGraphProjection {P : Type v} {X : Type w} {G : Type u}
    (lift : SimpleGraph P) (base : SimpleGraph X) (proj : P → X)
    (positions : P → Set G) : Prop where
  adj_position : ∀ ⦃x y⦄, lift.Adj x y → ∃ g, g ∈ positions x ∧ g ∈ positions y
  injective_at : ∀ g, Set.InjOn proj {x | g ∈ positions x}
  map_adj : ∀ ⦃x y⦄, lift.Adj x y → base.Adj (proj x) (proj y)
  adj_of_shared : ∀ ⦃g x y⦄, g ∈ positions x → g ∈ positions y →
    base.Adj (proj x) (proj y) → lift.Adj x y
  nonadj_subsingleton : ∀ ⦃x y⦄, x ≠ y → ¬ lift.Adj x y →
    (positions x ∩ positions y).Subsingleton

/-- An induced four- or five-cycle of a full coset picture lies at a single
position and projects injectively onto an induced cycle of the base. -/
theorem localize_short_coset_cycle {P : Type v} {X : Type w} {G : Type u}
    {lift : SimpleGraph P} {base : SimpleGraph X} {proj : P → X} {positions : P → Set G}
    (hproj : CosetGraphProjection lift base proj positions)
    {family : Set (Set G)} {d : Nat} (hF : HasCosetContractions family d)
    (hfamily : ∀ x, positions x ∈ family)
    {n : Nat} [NeZero n] (hn : n = 4 ∨ n = 5) (hnd : n ≤ d)
    (cycle : Fin n ↪ P)
    (induced : ∀ i j, lift.Adj (cycle i) (cycle j) ↔ CyclicAdjacent i j) :
    ∃ g, (∀ i, g ∈ positions (cycle i)) ∧ Function.Injective (proj ∘ cycle) ∧
      ∀ i j, base.Adj (proj (cycle i)) (proj (cycle j)) ↔ CyclicAdjacent i j := by
  let C : Fin n → Set G := fun i => positions (cycle i)
  have hc : CyclicCosets C := by
    constructor
    · intro i
      exact hproj.adj_position ((induced i (i + 1)).2 (Or.inl rfl))
    · intro i j hne hnc
      exact hproj.nonadj_subsingleton (fun he => hne (cycle.injective he))
        (fun ha => hnc ((induced i j).1 ha))
  have hmem : ∀ i, C i ∈ family := fun i => hfamily (cycle i)
  have hcommon : ∃ g, ∀ i, g ∈ C i := by
    rcases hn with rfl | rfl
    · exact common_of_four_cosets hnd hF hmem hc
    · exact common_of_five_cosets hnd hF hmem hc
  obtain ⟨g, hg⟩ := hcommon
  refine ⟨g, hg, ?_, ?_⟩
  · intro i j he
    exact cycle.injective (hproj.injective_at g (hg i) (hg j) he)
  · intro i j
    constructor
    · intro ha
      exact (induced i j).1 (hproj.adj_of_shared (hg i) (hg j) ha)
    · intro ha
      exact hproj.map_adj ((induced i j).2 ha)

end RamseyGroups
