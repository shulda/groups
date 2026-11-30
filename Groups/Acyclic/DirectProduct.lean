module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Product groups for private-mark selection

The coordinate groups provide the size and intersection properties used in
private-mark selection and overlap normalization.
-/

namespace RamseyGroups

universe u

variable {I : Type u}

theorem subgroupOn_monotone {G : Type*} [Group G] {K : Set I → Subgroup G}
    (hinter : ∀ D E, K D ⊓ K E = K (D ∩ E)) : Monotone K := by
  intro D E h
  exact inf_eq_left.mp ((hinter D E).trans (congrArg K (Set.inter_eq_left.mpr h)))

/-- Functions that can differ from one only at coordinates in the given set. -/
def coordinateSubgroup {M : Type*} [Group M] (privateMarks D : Set I) :
    Subgroup (↑privateMarksᶜ → M) where
  carrier := {x | ∀ i : ↑privateMarksᶜ, i.1 ∉ D → x i = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' {x y} hx hy i hi := by
    change x i * y i = 1
    rw [hx i hi, hy i hi, mul_one]
  inv_mem' {x} hx i hi := by
    change (x i)⁻¹ = 1
    rw [hx i hi, inv_one]

theorem coordinateSubgroup_inter {M : Type*} [Group M] (privateMarks D E : Set I) :
    coordinateSubgroup (M := M) privateMarks D ⊓ coordinateSubgroup privateMarks E =
      coordinateSubgroup privateMarks (D ∩ E) := by
  ext x
  constructor
  · intro hx i hi
    by_cases hD : i.1 ∈ D
    · exact hx.2 i (fun hE => hi ⟨hD, hE⟩)
    · exact hx.1 i hD
  · intro hx
    exact ⟨fun i hi => hx i (fun h => hi h.1),
      fun i hi => hx i (fun h => hi h.2)⟩

theorem coordinateSubgroup_empty {M : Type*} [Group M] (privateMarks : Set I) :
    coordinateSubgroup (M := M) privateMarks ∅ = ⊥ := by
  ext x
  rw [Subgroup.mem_bot]
  exact ⟨fun h => funext (fun i => h i (by simp)), fun h => h ▸ Subgroup.one_mem _⟩

theorem coordinateSubgroup_univ {M : Type*} [Group M] (privateMarks : Set I) :
    coordinateSubgroup (M := M) privateMarks Set.univ = ⊤ := by
  ext x
  constructor
  · exact fun _ => Subgroup.mem_top x
  · intro _ i hi
    exact False.elim (hi (Set.mem_univ _))

/-- All indices forbidden from carrying a nontrivial group have trivial join. -/
theorem coordinateSubgroup_privates {M : Type*} [Group M] (privateMarks : Set I) :
    coordinateSubgroup (M := M) privateMarks privateMarks = ⊥ := by
  ext x
  rw [Subgroup.mem_bot]
  exact ⟨fun h => funext (fun i => h i i.2), fun h => h ▸ Subgroup.one_mem _⟩

theorem coordinateSubgroup_private {M : Type*} [Group M] {privateMarks : Set I}
    {a : I} (ha : a ∈ privateMarks) :
    coordinateSubgroup (M := M) privateMarks {a} = ⊥ := by
  ext x
  rw [Subgroup.mem_bot]
  constructor
  · intro hx
    apply funext
    intro i
    apply hx i
    intro hi
    exact i.2 ((Set.mem_singleton_iff.mp hi).symm ▸ ha)
  · rintro rfl
    exact Subgroup.one_mem _

theorem coordinateSubgroup_singleton_card {M : Type*} [Group M] [Finite M] [Finite I]
    {privateMarks : Set I} {a : I} (ha : a ∉ privateMarks) :
    Nat.card M ≤ Nat.card (coordinateSubgroup (M := M) privateMarks {a}) := by
  classical
  let f : M → coordinateSubgroup (M := M) privateMarks {a} := fun m =>
    ⟨fun i => if i.1 = a then m else 1, fun i hi => ite_eq_right (by simpa using hi)⟩
  apply Nat.card_le_card_of_injective f
  intro x y heq
  have he := congrArg (fun z : coordinateSubgroup (M := M) privateMarks {a} =>
    z.val (⟨a, ha⟩ : ↑privateMarksᶜ)) heq
  simpa [f] using he

/-- Finite product groups give the subgroup sizes and exact intersections
needed for a private-mark selection. -/
theorem exists_private_mark_groups [Finite I] (privateMarks : Set I) (L : ℕ) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (K : Set I → Subgroup G),
      (∀ D E, K D ⊓ K E = K (D ∩ E)) ∧ K ∅ = ⊥ ∧ K Set.univ = ⊤ ∧ K privateMarks = ⊥ ∧
      (∀ a ∈ privateMarks, K {a} = ⊥) ∧ (∀ a ∉ privateMarks, L ≤ Nat.card (K {a})) := by
  let M := Multiplicative (ZMod (L + 1))
  let _ : Finite M := inferInstanceAs (Finite (Multiplicative (ZMod (L + 1))))
  have cardM : Nat.card M = L + 1 := Nat.card_zmod _
  refine ⟨↑privateMarksᶜ → M, inferInstance, inferInstance,
    coordinateSubgroup privateMarks, coordinateSubgroup_inter privateMarks,
    coordinateSubgroup_empty privateMarks, coordinateSubgroup_univ privateMarks,
    coordinateSubgroup_privates privateMarks, fun _ ha => coordinateSubgroup_private ha, ?_⟩
  intro a ha
  have h := coordinateSubgroup_singleton_card (M := M) ha
  rw [cardM] at h
  exact (Nat.le_succ L).trans h

end RamseyGroups
