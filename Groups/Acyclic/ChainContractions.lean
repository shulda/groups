module

public import Groups.Acyclic.CoherentQuotients
public import Mathlib.Algebra.BigOperators.Group.List.Basic

public section

/-! Closing words give cyclic chains of cosets. If their consecutive
triples are all disjoint, opening the last seam detects the closing
word in a chain action. -/

namespace RamseyGroups.AcyclicQuotients.WordQuotient

open scoped Pointwise

universe u

variable {I : Type u} {S : Finset I}

theorem lift_letter_eq (Q : WordQuotient S) : FreeGroup.lift Q.letter = Q.eval := by
  apply (FreeGroup.lift (α := I) (β := Q.GroupOf)).symm.injective
  funext a
  simp only [FreeGroup.lift_symm_apply, Function.comp_apply, FreeGroup.lift_apply_of, letter]

theorem subgroup_inter_support (Q : WordQuotient S) (D : Set I) :
    alphabetSubgroup Q.letter (D ∩ (↑S : Set I)) = alphabetSubgroup Q.letter D := by
  apply le_antisymm
  · exact Subgroup.closure_mono (Set.image_mono Set.inter_subset_left)
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, ha, rfl⟩
    by_cases h : a ∈ S
    · exact Subgroup.subset_closure ⟨a, ⟨ha, h⟩, rfl⟩
    · rw [Q.letter_eq_one h]
      exact Subgroup.one_mem _

private theorem prefix_mul_next {G : Type*} [Group G] {n : ℕ} [NeZero n]
    (a : Fin n → G) (hprod : (List.ofFn a).prod = 1) (i : Fin n) :
    ((List.ofFn a).take i.val).prod * a i = ((List.ofFn a).take (i + 1).val).prod := by
  have hl : i.val < (List.ofFn a).length := by simp
  have hp := List.prod_take_succ (List.ofFn a) i.val hl
  rw [List.getElem_ofFn] at hp
  have hi : i.val + 1 ≤ n := i.isLt
  have hval : (i + 1).val = (i.val + 1) % n := by
    change (i.val + 1 % n) % n = _
    rw [Nat.add_mod_mod]
  rw [hval]
  rcases Nat.lt_or_eq_of_le hi with hs | he
  · rw [Nat.mod_eq_of_lt hs]
    exact hp.symm
  · rw [he, Nat.mod_self, List.take_zero, List.prod_nil]
    rw [he, List.take_of_length_le (by simp), hprod] at hp
    exact hp.symm

/-- In the presence of exact alphabet intersections, the invariant for all
proper chains rules out every short cyclic word without contraction. -/
theorem contracts_of_modelsChains (Q : WordQuotient S) {d : ℕ}
    (hchain : Q.ModelsChains d)
    (hinter : ∀ D E, alphabetSubgroup Q.letter D ⊓ alphabetSubgroup Q.letter E =
      alphabetSubgroup Q.letter (D ∩ E)) :
    ContractsTrivialWords (alphabetSubgroup Q.letter) d := by
  classical
  intro n inst hn hd D a ha hprod
  let R (i : Fin n) := D i ∩ (↑S : Set I)
  have haR (i : Fin n) : a i ∈ alphabetSubgroup Q.letter (R i) := by
    change a i ∈ alphabetSubgroup Q.letter (D i ∩ (↑S : Set I))
    rw [Q.subgroup_inter_support]
    exact ha i
  suffices H : ∃ i, a (i + 1) ∈ (alphabetSubgroup Q.letter (R i ∩ R (i + 1)) : Set Q.GroupOf) *
      (alphabetSubgroup Q.letter (R (i + 1) ∩ R (i + 1 + 1)) : Set Q.GroupOf) by
    obtain ⟨i, u, hu, v, hv, he⟩ := H
    have mono {D E : Set I} (h : D ⊆ E) : alphabetSubgroup Q.letter D ≤ alphabetSubgroup Q.letter E :=
      Subgroup.closure_mono (Set.image_mono h)
    exact ⟨i, u, mono (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) hu,
      v, mono (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) hv, he⟩
  by_cases hall : ∃ i, R i = (↑S : Set I)
  · obtain ⟨i, hi⟩ := hall
    refine ⟨i, a (i + 1), ?_, 1, Subgroup.one_mem _, mul_one _⟩
    have hr : R (i + 1) ⊆ (↑S : Set I) := Set.inter_subset_right
    rw [hi, Set.inter_eq_right.mpr hr]
    exact haR (i + 1)
  have hproper (i : Fin n) : R i ⊂ (↑S : Set I) :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right, fun h => hall ⟨i, h⟩⟩
  by_contra! hbad
  let b (i : Fin n) := ((List.ofFn a).take i.val).prod
  have hnext (i : Fin n) : b i * a i = b (i + 1) := prefix_mul_next a hprod i
  let C (i : Fin n) := b i • (alphabetSubgroup Q.letter (R i) : Set Q.GroupOf)
  have hc (i : Fin n) : b i ∈ C i := mem_own_leftCoset (alphabetSubgroup Q.letter _).toSubmonoid _
  have hc' (i : Fin n) : b (i + 1) ∈ C i := by
    rw [← hnext i]
    exact mem_leftCoset _ (haR i)
  have ht (i : Fin n) : ¬∃ x, x ∈ C i ∧ x ∈ C (i + 1) ∧ x ∈ C (i + 1 + 1) := by
    rintro ⟨x, hxi, hxj, hxk⟩
    let u := (b (i + 1))⁻¹ * x
    let v := x⁻¹ * b (i + 1 + 1)
    have sameAnchor (j : Fin n) :
        C j = b (j + 1) • (alphabetSubgroup Q.letter (R j) : Set Q.GroupOf) :=
      (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp (hc' j))
    have hu : u ∈ alphabetSubgroup Q.letter (R i ∩ R (i + 1)) := by
      rw [← hinter]
      exact ⟨(mem_leftCoset_iff _).mp (sameAnchor i ▸ hxi), (mem_leftCoset_iff _).mp hxj⟩
    have hv : v ∈ alphabetSubgroup Q.letter (R (i + 1) ∩ R (i + 1 + 1)) := by
      rw [← hinter]
      refine ⟨?_, ?_⟩
      · have hv' := (mem_leftCoset_iff _).mp (sameAnchor (i + 1) ▸ hxj)
        simpa [v] using (alphabetSubgroup Q.letter _).inv_mem hv'
      · have hv' := (mem_leftCoset_iff _).mp hxk
        simpa [v] using (alphabetSubgroup Q.letter _).inv_mem hv'
    apply hbad i
    refine ⟨u, hu, v, hv, ?_⟩
    simp only [u, v, mul_assoc, mul_inv_cancel_left, ← hnext (i + 1), inv_mul_cancel_left]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  subst n
  have separated (i j k : Fin (m + 3)) (hij : j.val = i.val + 1) (hjk : k.val = j.val + 1) :
      ¬∃ x : Q.GroupOf, x ∈ C i ∧ x ∈ C j ∧ x ∈ C k := by
    have hs {i j : Fin (m + 3)} (h : j.val = i.val + 1) : i + 1 = j := by
      apply Fin.ext
      change (i.val + 1 % (m + 3)) % (m + 3) = j.val
      rw [Nat.add_mod_mod, ← h, Nat.mod_eq_of_lt j.isLt]
    rw [← hs hjk, ← hs hij]
    exact ht i
  have pre (i : Fin (m + 3)) : ∃ w ∈ words (R i), Q.eval w = a i := by
    apply Subgroup.mem_map.mp
    rw [Q.words_map]
    exact haR i
  choose w hw hwa using pre
  have hidentity : Q.eval (List.ofFn w).prod = 1 := by
    rw [← List.prod_hom, List.map_ofFn]
    simpa only [Function.comp_def, hwa] using hprod
  have hdet := CayleyChain.detects_wordProduct m Q.letter R b separated Q.square_letter w
    (fun i => ⟨b i, hc i⟩) (fun i => ⟨b (i + 1), hc' i⟩) hw
    (fun i => by
      change FreeGroup.lift Q.letter (w i) = (b i)⁻¹ * b (i + 1)
      rw [Q.lift_letter_eq, hwa, ← hnext i, inv_mul_cancel_left])
    (fun i => by
      change b i.succ = b (i.castSucc + 1)
      have he : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        change (i.val + 1 % (m + 3)) % (m + 3) = i.val + 1
        rw [Nat.add_mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [he])
  exact hdet (hchain _ hd R b hproper separated _ hidentity)

end RamseyGroups.AcyclicQuotients.WordQuotient
