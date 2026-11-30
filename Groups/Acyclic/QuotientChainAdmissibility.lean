module

public import Groups.Acyclic.BoundedModels
public import Groups.Acyclic.ChainContractions
public import Groups.Acyclic.ChainReduction

public section

/-!
# Coherent quotients supply admissible chain actions

Deleting alphabets gives exact subgroup intersections. The restricted-chain
action lemma then transfers the relations of every earlier quotient.
-/

namespace RamseyGroups.AcyclicQuotients

open CayleyChain
open scoped Pointwise

universe u

variable {I : Type u} {S : Finset I} {d : ℕ}
variable (old : (T : Proper S) → AcyclicWordQuotient d T.val)
variable (Q : WordQuotient S)
variable (coherent : ∀ T : Proper S, (old T).toWordQuotient.Coherent Q)

include coherent in
theorem WordQuotient.alphabet_inter_of_coherent (D E : Set I) :
    alphabetSubgroup Q.letter D ⊓ alphabetSubgroup Q.letter E =
      alphabetSubgroup Q.letter (D ∩ E) := by
  classical
  let T := S.filter fun a => a ∈ E
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hmem {a : I} : a ∈ T ↔ a ∈ S ∧ a ∈ E := Finset.mem_filter
  by_cases he : T = S
  · apply alphabetSubgroup_inf (MonoidHom.id Q.GroupOf)
    · exact fun _ _ => rfl
    · intro a ha
      exact Q.letter_eq_one (fun hw => ha (hmem.mp (he.symm ▸ hw)).2)
  · let h := coherent ⟨T, Finset.ssubset_iff_subset_ne.mpr ⟨hTS, he⟩⟩
    apply alphabetSubgroup_inf h.retract
    · intro a ha
      by_cases hs : a ∈ S
      · exact h.retract_letter (hmem.mpr ⟨hs, ha⟩)
      · rw [Q.letter_eq_one hs, map_one]
    · intro a ha
      exact h.retract_letter_eq_one (fun ht => ha (hmem.mp ht).2)

include coherent in
/-- Every bounded chain with masks in the current alphabet respects all the
relations required by the earlier quotients. -/
theorem admissible_ownChain_of_coherence {n : ℕ} (hn : n ≤ d)
    (D : Fin n → Set I) (anchor : Fin n → Q.GroupOf) (hD : ∀ i, D i ⊆ (↑S : Set I))
    (separated : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      ¬∃ x : Q.GroupOf, x ∈ anchor i • (alphabetSubgroup Q.letter (D i) : Set Q.GroupOf) ∧
        x ∈ anchor j • (alphabetSubgroup Q.letter (D j) : Set Q.GroupOf) ∧
        x ∈ anchor k • (alphabetSubgroup Q.letter (D k) : Set Q.GroupOf)) :
    Admissible old (representation Q.letter D anchor separated Q.square_letter) := by
  constructor
  · intro a ha
    ext v
    simp only [representation, FreeGroup.lift_apply_of, Equiv.Perm.one_apply]
    apply ChainSeams.OpenInvolution.glue_apply_of_no_support
    intro x hx
    rw [mem_letterInvolution_supported] at hx
    exact (ha (hD x.1 hx)).elim
  · intro a
    ext v
    simp only [map_mul, representation, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply]
    exact ChainSeams.OpenInvolution.glue_involution _ v
  · intro T w hw hv
    let A := (old T).toWordQuotient
    let h := coherent T
    have hmodel := (old T).models_chains
    unfold WordQuotient.ModelsChains at hmodel
    refine representation_eq_one_on_sublanguage D anchor hn separated Q.square_letter
      A.square_letter (WordQuotient.alphabet_inter_of_coherent old Q coherent)
      h.include h.include_injective h.include_range
      (fun a ha => h.include_letter ha) ?_ hw ?_
    · intro m hm E base hE hsep w he
      rw [A.lift_letter_eq] at he
      exact hmodel m hm E base hE hsep w he
    · rw [A.lift_letter_eq]
      exact hv

end RamseyGroups.AcyclicQuotients
