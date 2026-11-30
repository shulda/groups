module

public import Groups.Transfer.ProfileStarVisits
public import Groups.Transfer.StarVisitGluing
public import Groups.Transfer.FiniteStep

@[expose] public section

/-! Join profile syllable paths at the partial products of the source word. -/

namespace RamseyGroups.SubgroupProfile.StarData

universe u v w

variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable {p : J → SubgroupProfile G D} {edge : J}
variable (s : StarData (ι := ι) (C := C) p edge)

/-- Every lifted word gives one labelled segment per syllable, with adjoining
segments meeting at the same partial product. -/
theorem exists_liftedVisitSegments {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L)
    (word : List (Syllable (s.liftedProfile h hL))) (g : s.FullStar) :
    ∃ segments : List s.VisitSegment, segments.length = word.length ∧
      segments.IsChain (fun a b => a.finish = b.start) ∧
      (∀ a ∈ segments.head?, a.start = g) ∧
      (∀ a ∈ segments.getLast?, a.finish = g * sourceProduct word) ∧
      (segments.map VisitSegment.targetProduct).prod = targetProduct word ∧
      ∀ a ∈ segments, ∀ v ∈ a.visits, s.HasVisitValue v.1 v.2 := by
  induction word generalizing g with
  | nil => exact ⟨[], rfl, .nil, by simp, by simp, rfl, by simp⟩
  | cons a word ih =>
    rcases a with ⟨j, y⟩
    obtain ⟨x, rfl⟩ :=
      (MonoidHom.ofInjective (s.smallIntoFull_injective j)).surjective y
    obtain ⟨visits, hne, hd, hf, hl, hc, hi, ho, hp, hv⟩ :=
      s.exists_translatedCosetVisits h hL j g x
    let first : s.VisitSegment := ⟨g, g * s.smallIntoFull j x, visits, hne, hc, hf, hl, hd, hi, ho⟩
    obtain ⟨segments, hlen, hchain, hstart, hend, hvalue, hvalid⟩ := ih first.finish
    refine ⟨first :: segments, by simp [hlen], hchain.cons ?_, by simp [first], ?_, ?_, ?_⟩
    · exact fun a ha => (hstart a ha).symm
    · intro a ha
      cases segments with
      | nil =>
        have hw : word = [] := List.length_eq_zero_iff.mp hlen.symm
        subst word
        simp only [List.getLast?_singleton, Option.mem_some] at ha
        subst a
        change g * s.smallIntoFull j x = g * (s.smallIntoFull j x * 1)
        rw [mul_one]
      | cons b segments =>
        rw [List.getLast?_cons_cons] at ha
        exact (hend a ha).trans (mul_assoc _ _ _)
    · change first.targetProduct * (segments.map VisitSegment.targetProduct).prod =
        (s.liftedProfile h hL j).value
          (MonoidHom.ofInjective (s.smallIntoFull_injective j) x) * targetProduct word
      rw [s.liftedProfile_apply, hvalue]
      exact congrArg (· * targetProduct word) hp
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hv
      · exact hvalid a ha

/-- Passing to the profile sub-stars halves the bounded product length. -/
theorem lifted_reflectsProducts {L : ℕ} (h : ReflectsProducts p (2 * L)) (hL : 2 ≤ 2 * L) :
    ReflectsProducts (s.liftedProfile h hL) L := by
  intro word hlen hsource
  obtain ⟨segments, hsize, hchain, hfirst, hlast, hprod, hvalues⟩ :=
    s.exists_liftedVisitSegments h hL word 1
  have hcount : segments.length ≤ L := hsize.trans_le hlen
  rw [← hprod]
  exact visitCircuit_targetProduct_eq_one_of_visitValues segments hchain hfirst
    (fun a ha => by simpa [hsource] using hlast a ha) h hcount hvalues

end RamseyGroups.SubgroupProfile.StarData

namespace RamseyGroups.Transfer

/-- The star step satisfies the bounded profile condition needed for transfer. -/
theorem hasStarProfilePreservation : HasStarProfilePreservation := by
  intro I J G C D _ _ _ p edge s L h hL
  exact s.lifted_reflectsProducts h hL

end RamseyGroups.Transfer
