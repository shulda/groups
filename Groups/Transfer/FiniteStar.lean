module

public import Groups.Transfer.FiniteAmalgamation
public import Mathlib.Algebra.Group.ULift
public import Groups.Transfer.StarAmalgam

public section

/-! A finite family of finite groups attached along subgroups of a common finite group. -/

namespace RamseyGroups

universe u v w z

/-- All vertex groups of a finite star embed compatibly into a single finite group. -/
theorem finite_star_amalgamation
    {ι : Type z} [Finite ι] {G : Type v} [Group G] [Finite G]
    {E : ι → Type u} [∀ a, Group (E a)]
    {K : ι → Type w} [∀ a, Group (K a)] [∀ a, Finite (K a)]
    (f : ∀ a, E a →* G) (g : ∀ a, E a →* K a)
    (hf : ∀ a, Function.Injective (f a)) (hg : ∀ a, Function.Injective (g a)) :
    ∃ (P : Type (max u v w)) (_ : Group P) (_ : Finite P) (i : G →* P) (j : ∀ a, K a →* P),
      Function.Injective i ∧ (∀ a, Function.Injective (j a)) ∧ ∀ a, i.comp (f a) = (j a).comp (g a) := by
  classical
  have aux (s : Finset ι) :
      ∃ (P : Type (max u v w)) (_ : Group P) (_ : Finite P)
        (i : G →* P) (j : ∀ a ∈ s, K a →* P),
        Function.Injective i ∧ (∀ a ha, Function.Injective (j a ha)) ∧
          ∀ a ha, i.comp (f a) = (j a ha).comp (g a) := by
    induction s using Finset.induction_on with
    | empty =>
      let equiv : G ≃* ULift.{max u w} G := MulEquiv.ulift.symm
      refine ⟨ULift.{max u w} G, inferInstance, inferInstance, equiv.toMonoidHom,
        fun a ha => (Finset.notMem_empty a ha).elim, equiv.injective, ?_, ?_⟩
      · intro a ha
        exact (Finset.notMem_empty a ha).elim
      · intro a ha
        exact (Finset.notMem_empty a ha).elim
    | @insert a s _ ih =>
      obtain ⟨P, _, _, i, j, hi, hj, hj_comp⟩ := ih
      obtain ⟨Ω, _, incl, new, hincl, hnew, hamalg, _⟩ :=
        finite_permutation_strong_amalgamation (i.comp (f a)) (g a) (hi.comp (hf a)) (hg a)
      let j' (b : ι) (hb : b ∈ insert a s) : K b →* Equiv.Perm Ω :=
        if h : b = a then h.symm ▸ new
        else incl.comp (j b (Finset.mem_of_mem_insert_of_ne hb h))
      refine ⟨Equiv.Perm Ω, inferInstance, inferInstance, incl.comp i, j', hincl.comp hi, ?_, ?_⟩
      · intro b hb
        by_cases h : b = a
        · subst b
          simpa only [j', dite_eq_left rfl] using hnew
        · simpa only [j', dite_eq_right h, MonoidHom.coe_comp] using hincl.comp (hj b (Finset.mem_of_mem_insert_of_ne hb h))
      · intro b hb
        by_cases h : b = a
        · subst b
          simpa only [j', dite_eq_left rfl, MonoidHom.comp_assoc] using hamalg
        · simp only [j', dite_eq_right h, MonoidHom.comp_assoc, hj_comp b (Finset.mem_of_mem_insert_of_ne hb h)]
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨P, _, _, i, j, hi, hj, hcompat⟩ := aux Finset.univ
  exact ⟨P, inferInstance, inferInstance, i, fun a => j a (Finset.mem_univ a), hi,
    fun a => hj a (Finset.mem_univ a), fun a => hcompat a (Finset.mem_univ a)⟩

namespace Transfer.StarAmalgam

variable {ι : Type v} [Finite ι] {C : Type u} [Group C] [Finite C]
variable {P E : ι → Type u} [∀ i, Group (P i)] [∀ i, Finite (P i)] [∀ i, Group (E i)]

/-- The star has a finite homomorphic image that is faithful on each vertex group. -/
theorem exists_finite_hom_injective_vertices
    (c : ∀ i, E i →* C) (l : ∀ i, E i →* P i)
    (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i)) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (q : StarAmalgam c l →* Q),
      Function.Injective (q.comp (center c l)) ∧
        ∀ i, Function.Injective (q.comp (leaf c l i)) := by
  obtain ⟨Q, _, _, f, g, hf, hg, compatible⟩ := finite_star_amalgamation c l hc hl
  refine ⟨Q, inferInstance, inferInstance, lift c l f g compatible, ?_, ?_⟩
  · intro a b h
    exact hf (by simpa only [MonoidHom.comp_apply, lift_center] using h)
  · intro i a b h
    exact hg i (by simpa only [MonoidHom.comp_apply, lift_leaf] using h)

end Transfer.StarAmalgam

end RamseyGroups
