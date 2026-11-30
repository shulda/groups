module

public import Groups.Transfer.InitialStage
public import Groups.Ordered.SubgroupTransfer

public section

/-!
# Finite-family transfer of subgroup charts

Start with all original tables in a finite quotient of their free product.
Perform one Hales–Jewett step per marked subgroup. The final length-two
condition gives a common label map, and choosing leaves backwards gives
one colour per marked subgroup.
-/

namespace RamseyGroups
namespace Transfer

open SubgroupProfile

/-- Finite-family transfer follows from the bounded-product condition for
the star step and bounded integral metric EPPA. -/
theorem hasSubgroupFamilyTransfer_of_star_preservation
    (preservation : HasStarProfilePreservation)
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d) : HasSubgroupFamilyTransfer := by
  intro D I _ _ table marks finiteTable finiteMarks covered r hr
  classical
  let R : Set (Subgroup D) := Set.range table ∪ marks
  let _ : Finite R := (Set.finite_range table |>.union finiteMarks).to_subtype
  let region (j : R) : Subgroup D := j
  have finiteRegion (j : R) : Finite (region j) := by
    rcases j.2 with ⟨i, hi⟩ | hj
    · change Finite (j : Subgroup D)
      rw [← hi]
      exact finiteTable i
    · have hcover := covered (j : Subgroup D) hj
      obtain ⟨i, hi⟩ := hcover
      let _ := finiteTable i
      exact Finite.of_injective (Subgroup.inclusion hi) (Subgroup.inclusion_injective _)
  let marksList := finiteMarks.toFinset.toList
  have marks_iff (H : Subgroup D) : H ∈ marksList ↔ H ∈ marks := by simp [marksList]
  let Good (L : ℕ) (A : Stage table) := 1 ≤ L ∧
    ∃ s : Stage.TrackedProfiles A region, ReflectsProducts s.profile L
  have hStart : 1 ≤ 2 ^ marksList.length * 2 := by
    have hp : 0 < 2 ^ marksList.length := by positivity
    omega
  obtain ⟨A, s, hs⟩ := Stage.exists_initial_stage table region finiteTable finiteRegion eppa hStart
  have hstep (H : Subgroup D) (hH : H ∈ marksList) (A' : Stage table) (L : ℕ)
      (h : Good (2 * L) A') : ∃ B, Good L B ∧ A'.Focuses B r H := by
    obtain ⟨hpos, v, hv⟩ := h
    have hn : 1 ≤ L := by omega
    let j : R := ⟨H, Or.inr ((marks_iff H).mp hH)⟩
    obtain ⟨B, ht, hB⟩ := v.exists_finite_step finiteRegion preservation eppa hr hn hv j
    exact ⟨B, ⟨hn, ht⟩, hB⟩
  obtain ⟨B, ⟨_, t, ht⟩, chain⟩ :=
    Stage.exists_chain_of_halving Good marksList hstep A 2 ⟨hStart, s, hs⟩
  obtain ⟨back, hback⟩ := t.exists_backMap ht (by omega)
    (fun i => ⟨⟨table i, Or.inl ⟨i, rfl⟩⟩, le_rfl⟩)
  choose e he using A.inhabited
  refine ⟨B.Host, inferInstance, inferInstance, ⟨{
    label := back
    Lifts := fun i => B.lifts i
    lift := fun _ e => e
    agrees := fun i e x => hback i e e.2 x
    synchronize := ?_ }⟩⟩
  intro colour
  obtain ⟨f, hf, hc⟩ := chain.pick colour
  have goodColour (H : marks) : ∃ c : Fin r, ∀ i (h : H.1 ≤ table i),
      colour (Set.range (((f.comp (e i)).comp (Subgroup.inclusion h)) :
        H.1 →* B.Host)) = c := by
    obtain ⟨c, hcolour⟩ := hc H.1 ((marks_iff _).mpr H.2)
    exact ⟨c, fun i h => hcolour i h (e i) (he i)⟩
  choose c hc' using goodColour
  let readback (X : Set D) : Fin r :=
    if h : ∃ H : marks, (H.1 : Set D) = X then c h.choose else ⟨0, hr⟩
  refine ⟨fun i => ⟨f.comp (e i), hf i (e i) (he i)⟩, readback, ?_⟩
  intro i H hH h
  have hz : ∃ K : marks, (K.1 : Set D) = (H : Set D) := ⟨⟨H, hH⟩, rfl⟩
  have heq : hz.choose = ⟨H, hH⟩ := Subtype.ext (SetLike.coe_injective hz.choose_spec)
  change colour (Set.range (((f.comp (e i)).comp (Subgroup.inclusion h)) :
    H →* B.Host)) = readback (H : Set D)
  simpa only [readback, dite_eq_left hz, heq] using hc' ⟨H, hH⟩ i h

end Transfer
end RamseyGroups
