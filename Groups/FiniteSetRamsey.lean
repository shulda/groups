module

public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace RamseyGroups

universe u

private theorem exists_pivot_colouring {K : Type*} [Nonempty K]
    {m : ℕ}
    (lowerRank : ∀ n : ℕ, ∃ N : ℕ, ∀ (V : Type u) [DecidableEq V] (T : Finset V), N ≤ T.card →
      ∀ colour : Finset V → K, ∃ U ⊆ T, n ≤ U.card ∧
        ∃ c : K, ∀ S ⊆ U, S.card = m → colour S = c)
    (l : ℕ) :
    ∃ N : ℕ, ∀ (V : Type u) [DecidableEq V] (T : Finset V), N ≤ T.card →
      ∀ colour : Finset V → K, ∃ U ⊆ T, l ≤ U.card ∧
        ∃ label : V → K, ∀ S ⊆ U, S.card = m + 1 →
          ∃ x ∈ S, colour S = label x := by
  classical
  induction l with
  | zero =>
      refine ⟨0, fun V _ T _ colour => ⟨∅, Finset.empty_subset T, by simp,
        fun _ => Classical.choice inferInstance, ?_⟩⟩
      intro S hS hcard
      have h := Finset.card_le_card hS
      simp only [Finset.card_empty] at h
      omega
  | succ l ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, hN⟩ := lowerRank M
      refine ⟨N + 1, fun V _ T hT colour => ?_⟩
      have hpositive : 0 < T.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpositive
      have ht : N ≤ (T.erase x).card := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨U, hU, hUc, c, hc⟩ := hN V (T.erase x) ht (fun S => colour (insert x S))
      obtain ⟨W, hW, hWc, label, hlabel⟩ := hM V U hUc colour
      have hxW : x ∉ W := fun hw => Finset.notMem_erase x T (hU (hW hw))
      refine ⟨insert x W, Finset.insert_subset_iff.mpr
        ⟨hx, hW.trans (hU.trans (Finset.erase_subset _ _))⟩,
        by simpa [Finset.card_insert_of_notMem hxW] using Nat.succ_le_succ hWc,
        fun y => if y = x then c else label y, ?_⟩
      intro S hS hcard
      by_cases hxS : x ∈ S
      · have herase : S.erase x ⊆ U := by
          intro y hy
          rcases Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hy)) with he | hw
          · exact ((Finset.ne_of_mem_erase hy) he).elim
          · exact hW hw
        refine ⟨x, hxS, ?_⟩
        have h := hc (S.erase x) herase (by rw [Finset.card_erase_of_mem hxS, hcard]; omega)
        simpa [Finset.insert_erase hxS] using h
      · have hSW : S ⊆ W := by
          intro y hy
          rcases Finset.mem_insert.mp (hS hy) with rfl | hw
          · exact (hxS hy).elim
          · exact hw
        obtain ⟨y, hy, he⟩ := hlabel S hSW hcard
        exact ⟨y, hy, by simpa [ne_of_mem_of_not_mem hy hxS] using he⟩

/-- For each rank and target size, any sufficiently large finite set has a
subset of the target size on whose given-rank subsets the colour is constant. -/
theorem finiteSetRamsey {K : Type*} [Fintype K] [Nonempty K]
    (m n : ℕ) :
    ∃ N : ℕ, ∀ (V : Type u) [DecidableEq V] (T : Finset V), N ≤ T.card →
      ∀ colour : Finset V → K, ∃ U ⊆ T, n ≤ U.card ∧
        ∃ c : K, ∀ S ⊆ U, S.card = m → colour S = c := by
  classical
  induction m generalizing n with
  | zero =>
      refine ⟨n, fun _ _ T hT colour => ⟨T, Finset.Subset.rfl, hT, colour ∅, ?_⟩⟩
      intro S _ hS
      rw [Finset.card_eq_zero.mp hS]
  | succ m ih =>
      obtain ⟨N, hN⟩ := exists_pivot_colouring ih (Fintype.card K * n)
      refine ⟨N, fun V _ T hT colour => ?_⟩
      obtain ⟨U, hU, hUc, label, hlabel⟩ := hN V T hT colour
      obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
        (f := label) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        Finset.univ_nonempty (by simpa only [Finset.card_univ] using hUc)
      refine ⟨U.filter (fun x => label x = c), (Finset.filter_subset _ _).trans hU,
        hc, c, ?_⟩
      intro S hS hcard
      obtain ⟨x, hx, he⟩ := hlabel S (hS.trans (Finset.filter_subset _ _)) hcard
      exact he.trans ((Finset.mem_filter.mp (hS hx)).2)

end RamseyGroups
