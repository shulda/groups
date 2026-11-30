module

public import Groups.Acyclic.BoundedModels
public import Groups.Acyclic.ChainContractions
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Lattice.Fold

public section

/-!
# Extending the coherent quotients

Suppose restriction to a smaller alphabet preserves every earlier word
relation on each separated chain. Then the universal bounded action
contains every chain belonging to its own quotient. The size estimate
uses only the earlier proper alphabet subgroups, so no recursive bound
on the size of the new quotient is needed.
-/

namespace RamseyGroups.AcyclicQuotients

open scoped Pointwise

universe u

variable {I : Type u} {S : Finset I} {d : ℕ}

/-- The geometric restriction lemma, stated on a separated chain inside
any quotient coherent with all its proper parts. -/
@[expose] def HasAdmissibleChains (I : Type u) (d : ℕ) : Prop :=
  ∀ (S : Finset I) (old : (T : Proper S) → AcyclicWordQuotient d T.val)
    (Q : WordQuotient S), (∀ T, (old T).toWordQuotient.Coherent Q) →
    ∀ (n : ℕ), n ≤ d → ∀ (D : Fin n → Set I) (anchor : Fin n → Q.GroupOf),
      (∀ i, D i ⊂ (↑S : Set I)) →
      ∀ (separated : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
        ¬∃ x : Q.GroupOf, x ∈ anchor i • (alphabetSubgroup Q.letter (D i) : Set Q.GroupOf) ∧
          x ∈ anchor j • (alphabetSubgroup Q.letter (D j) : Set Q.GroupOf) ∧
          x ∈ anchor k • (alphabetSubgroup Q.letter (D k) : Set Q.GroupOf)),
      Admissible old (CayleyChain.representation Q.letter D anchor separated Q.square_letter)

theorem coherent_extensions_of_admissible_chains [Finite I]
    (admissible : HasAdmissibleChains I d)
    (intersections : ∀ (S : Finset I) (old : (T : Proper S) → AcyclicWordQuotient d T.val)
      (Q : WordQuotient S), (∀ T, (old T).toWordQuotient.Coherent Q) →
      ∀ D E, alphabetSubgroup Q.letter D ⊓ alphabetSubgroup Q.letter E =
        alphabetSubgroup Q.letter (D ∩ E)) :
    HasCoherentExtensions I d := by
  classical
  unfold HasCoherentExtensions
  intro S old coherent
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (Proper S) := Fintype.ofFinite _
  let cardinal := fun T : Proper S => Nat.card (old T).toWordQuotient.GroupOf
  let m := Finset.univ.sup cardinal
  let b := max 2 (max m (d * m))
  have hm (T : Proper S) : cardinal T ≤ m := Finset.le_sup (Finset.mem_univ _)
  have hsize (T : Proper S) : cardinal T ≤ b :=
    (hm T).trans ((le_max_left _ _).trans (le_max_right _ _))
  let detect := detects_each_letter old (le_max_left _ _) coherent hsize
  let Q : WordQuotient S := universal old b detect
  have hQ (T : Proper S) : (old T).toWordQuotient.Coherent Q :=
    coherent_universal old detect coherent T (hsize T)
  have hchain : Q.ModelsChains d := by
    intro n hn D anchor proper separated w hw
    have hcard (i : Fin n) : Nat.card (alphabetSubgroup Q.letter (D i)) ≤ m := by
      let T : Finset I := S.filter fun a => a ∈ D i
      have hT : (↑T : Set I) = D i := by
        ext a
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨(proper i).le h, h⟩⟩
      have hs : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun ht =>
          (Set.ssubset_iff_subset_ne.mp (proper i)).2 (hT.symm.trans (congrArg (fun U : Finset I => (↑U : Set I)) ht))⟩
      rw [← hT, (hQ ⟨T, hs⟩).card_subgroup]
      exact hm ⟨T, hs⟩
    have hv := CayleyChain.card_vertices_le_of_blocks Q.letter D anchor separated hcard
    have hb : Nat.card (CayleyChain.Vertices Q.letter D anchor separated) ≤ b :=
      (hv.trans (Nat.mul_le_mul_right m hn)).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hadm := admissible S old Q hQ n hn D anchor proper separated
    by_contra hb'
    exact universal_detects old detect hb hadm hb' hw
  exact ⟨⟨Q, Q.contracts_of_modelsChains hchain (intersections S old Q hQ), hchain⟩, hQ⟩

end RamseyGroups.AcyclicQuotients
