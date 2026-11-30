module

public import Groups.Transfer.Profiles
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.FiniteIndexNormalSubgroup

@[expose] public section

/-!
# Separating all short products of profile fibres

The bounded product condition is a finite collection of avoidance conditions when
each profile has finite range and there are finitely many profiles. Each avoidance
condition concerns a product of fibres for a fixed tuple of values.
-/

open scoped Pointwise

namespace RamseyGroups
namespace SubgroupProfile

variable {ι G D : Type*} [Group G] [Group D]
variable (p : ι → SubgroupProfile G D)

abbrev ValueSyllable := Σ i, (p i).value.range

def valueSyllable (u : Syllable p) : ValueSyllable p :=
  ⟨u.1, ⟨(p u.1).value u.2, ⟨u.2, rfl⟩⟩⟩

def valueProduct (v : List (ValueSyllable p)) : D :=
  (v.map fun u => (u.2 : D)).prod

@[simp]
theorem valueProduct_map (w : List (Syllable p)) :
    valueProduct p (w.map (valueSyllable p)) = targetProduct w := by
  simp [valueProduct, targetProduct, valueSyllable, List.map_map, Function.comp_def]

/-- The elements of the domain with the specified profile value. -/
def fiber (u : ValueSyllable p) : Set G :=
  {x | ∃ a : Syllable p, valueSyllable p a = u ∧ (a.2 : G) = x}

def fiberProduct (v : List (ValueSyllable p)) : Set G :=
  (v.map (fiber p)).prod

theorem mem_fiberProduct (v : List (ValueSyllable p)) (x : G) :
    x ∈ fiberProduct p v ↔
      ∃ w : List (Syllable p), w.map (valueSyllable p) = v ∧ sourceProduct w = x := by
  induction v generalizing x with
  | nil => simp [fiberProduct, sourceProduct, Set.mem_one, eq_comm]
  | cons u v ih =>
    change x ∈ fiber p u * fiberProduct p v ↔ _
    rw [Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨z, hzt, hzs⟩ := ha
      obtain ⟨w, hwt, hws⟩ := (ih b).mp hb
      refine ⟨z :: w, by rw [List.map_cons, hzt, hwt], ?_⟩
      change (z.2 : G) * sourceProduct w = a * b
      rw [hzs, hws]
    · rintro ⟨w, hw, rfl⟩
      cases w with
      | nil => simp at hw
      | cons z w =>
        change valueSyllable p z :: w.map (valueSyllable p) = u :: v at hw
        obtain ⟨hz, hw⟩ := List.cons.inj hw
        exact ⟨z.2, ⟨z, hz, rfl⟩, sourceProduct w, (ih _).mpr ⟨w, hw, rfl⟩, rfl⟩

theorem one_notMem_fiberProduct {L : ℕ} (h : ReflectsProducts p L)
    (v : List (ValueSyllable p)) (hv : v.length ≤ L) (hbad : valueProduct p v ≠ 1) :
    1 ∉ fiberProduct p v := by
  intro hmem
  obtain ⟨w, rfl, hn⟩ := (mem_fiberProduct p v 1).mp hmem
  exact hbad ((valueProduct_map p w).trans (h w (by simpa using hv) hn))

theorem exists_common_refinement {I : Type*} [Finite I]
    (N : I → FiniteIndexNormalSubgroup G) :
    ∃ K : FiniteIndexNormalSubgroup G, ∀ i, K ≤ N i := by
  let K : Subgroup G := ⨅ i, (N i).toSubgroup
  let _ : K.Normal := Subgroup.normal_iInf_normal (fun i => (N i).isNormal')
  let _ : K.FiniteIndex := Subgroup.finiteIndex_iInf (fun i => (N i).isFiniteIndex')
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup K, fun i => ?_⟩
  change K ≤ (N i).toSubgroup
  exact iInf_le _ i

/-- Simultaneous finite avoidance. An input separating each individual product of
fibres yields a finite-index normal subgroup that works for every tuple at once. -/
theorem exists_reflectsProductsAlong_quotient [Finite ι] {L : ℕ}
    (hFinite : ∀ i, Finite ((p i).value.range)) (h : ReflectsProducts p L)
    (hSep : ∀ v : List (ValueSyllable p), v.length ≤ L → 1 ∉ fiberProduct p v →
      ∃ N : FiniteIndexNormalSubgroup G, ∀ x ∈ N, x ∉ fiberProduct p v) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ReflectsProductsAlong p (QuotientGroup.mk' N.toSubgroup) L := by
  classical
  let _ : ∀ i, Finite ((p i).value.range) := hFinite
  let Pattern := Σ k : Fin (L + 1), Fin k.val → ValueSyllable p
  let words (a : Pattern) := List.ofFn a.2
  let Bad := {a : Pattern // valueProduct p (words a) ≠ 1}
  have hSepBad (a : Bad) :
      ∃ N : FiniteIndexNormalSubgroup G, ∀ x ∈ N, x ∉ fiberProduct p (words a.1) := by
    have hlen : (words a.1).length ≤ L := by
      simpa [words] using Nat.lt_succ_iff.mp a.1.1.isLt
    exact hSep _ hlen (one_notMem_fiberProduct p h _ hlen a.2)
  choose N hN using hSepBad
  obtain ⟨K, hK⟩ := exists_common_refinement N
  refine ⟨K, reflectsProductsAlong_quotient K.toSubgroup ?_⟩
  intro w hw hmem
  by_contra ht
  let v := w.map (valueSyllable p)
  have hv : v.length < L + 1 := by simpa [v] using Nat.lt_succ_of_le hw
  let code : Pattern := ⟨⟨v.length, hv⟩, v.get⟩
  have hd : words code = v := List.ofFn_get v
  have hb : valueProduct p (words code) ≠ 1 := by
    rw [hd, valueProduct_map]
    exact ht
  let a : Bad := ⟨code, hb⟩
  have hprod : sourceProduct w ∈ fiberProduct p (words a.1) := by
    rw [show words a.1 = v from hd]
    exact (mem_fiberProduct p v _).mpr ⟨w, rfl, rfl⟩
  exact hN a _ (hK a hmem) hprod

end SubgroupProfile
end RamseyGroups
