module

public import Groups.Acyclic.DirectProduct
public import Groups.Acyclic.CyclicWords
public import Groups.Acyclic.Retractions
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Grouping independent generators into large subgroups

Each public mark receives a disjoint block of letters. Exact intersections
and the short-coset-cycle condition pass from individual letters to these
blocks, and their size gives the requested subgroup size.
-/

namespace RamseyGroups

open Set

universe u

/-- The conclusion of the finite Cayley-chain construction on an alphabet. -/
def FiniteAcyclicAlphabet (d : ℕ) : Prop :=
  ∀ (S : Type u) [Finite S],
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (s : S → G),
      alphabetSubgroup s univ = ⊤ ∧ (∀ a, s a ≠ 1) ∧
      (∀ E : Set S, ∃ r : G →* G,
        (∀ a ∈ E, r (s a) = s a) ∧ (∀ a ∉ E, r (s a) = 1)) ∧
      ContractsTrivialWords (alphabetSubgroup s) d

/-- Acyclic alphabet groups give the input used by the coset lift,
including the size and triviality constraints on single marks. -/
theorem exists_acyclic_mark_groups_of_alphabets (d : ℕ) (h : FiniteAcyclicAlphabet.{u} d)
    {I : Type u} [Finite I] (privateMarks : Set I) (L : ℕ) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (K : Set I → Subgroup G),
      (∀ D E, K D ⊓ K E = K (D ∩ E)) ∧ K ∅ = ⊥ ∧ K univ = ⊤ ∧ K privateMarks = ⊥ ∧
      (∀ a ∈ privateMarks, K {a} = ⊥) ∧ (∀ a ∉ privateMarks, L ≤ Nat.card (K {a})) ∧
      HasCosetContractions (subgroupCosets K) d := by
  classical
  let S := (↑privateMarksᶜ : Type u) × Fin L
  let B (D : Set I) : Set S := {s | s.1.1 ∈ D}
  obtain ⟨G, group, finG, s, htop, hne, hdelete, hwords⟩ := h S
  let K (D : Set I) := alphabetSubgroup s (B D)
  have hinter (D E : Set S) :
      alphabetSubgroup s D ⊓ alphabetSubgroup s E = alphabetSubgroup s (D ∩ E) := by
    obtain ⟨r, hr, hr'⟩ := hdelete E
    exact alphabetSubgroup_inf r hr hr'
  have hinter' (D E : Set I) : K D ⊓ K E = K (D ∩ E) :=
    hinter (B D) (B E)
  have hprivates : K privateMarks = ⊥ := by
    have hB : B privateMarks = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun a ha => a.1.2 ha)
    simp [K, hB]
  have hprivate (i : I) (hi : i ∈ privateMarks) : K {i} = ⊥ := by
    have hle := subgroupOn_monotone hinter' (Set.singleton_subset_iff.mpr hi)
    exact le_bot_iff.mp (hle.trans_eq hprivates)
  refine ⟨G, group, finG, K, hinter', alphabetSubgroup_empty s, htop,
    hprivates, hprivate, ?_, ?_⟩
  · intro i hi
    let label (j : Fin L) : S := (⟨i, hi⟩, j)
    let w (j : Fin L) : K {i} :=
      ⟨s (label j), Subgroup.subset_closure ⟨label j, rfl, rfl⟩⟩
    rw [← Nat.card_fin L]
    apply Nat.card_le_card_of_injective w
    intro j j' heq
    by_contra hne'
    obtain ⟨r, hkeep, hdrop⟩ := hdelete {label j}
    apply hne (label j)
    have hnot : label j' ∉ ({label j} : Set S) := by
      intro hk
      have hh := congrArg Prod.snd (Set.mem_singleton_iff.mp hk)
      exact hne' hh.symm
    have he := congrArg (fun t : K {i} => r t.1) heq
    change r (s (label j)) = r (s (label j')) at he
    rwa [hkeep _ rfl, hdrop _ hnot] at he
  · have hcosets := hasCosetContractions_of_contractsTrivialWords hinter hwords
    intro n inst hn hd C hc hnear
    apply hcosets n hn hd C _ hnear
    intro i
    obtain ⟨D, g, hg⟩ := hc i
    exact ⟨B D, g, hg⟩

end RamseyGroups
