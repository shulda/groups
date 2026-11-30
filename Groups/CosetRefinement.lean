module

public import Groups.CosetTagSelection
public import Groups.PictureIteration

@[expose] public section

namespace RamseyGroups.ProjectedPicture

variable {A B C I G : Type} [Group G] [Finite G]

/-- Lift the whole chart family and retain exactly the chosen pairs of chart
and position. The base footprint of every retained chart is unchanged. -/
def cosetRefinement (P : ProjectedPicture B C) (carriers : I → Set P.Points)
    (groupOn : Set I → Subgroup G) (keep : Set (P.Index × G)) : ProjectedPicture B C where
  Points := CosetPoint (fun x => groupOn {i | x ∈ carriers i})
  Index := keep
  finitePoints := Finite.of_injective
    (fun z => (z.vertex, z.positions)) (fun _ _ h => CosetPoint.ext
      (congrArg Prod.fst h) (congrArg Prod.snd h))
  finiteIndex := inferInstance
  chart i := CosetPoint.chartAt (P.chart i.val.1) i.val.2
  active := Set.univ
  project x := P.project x.vertex
  project_injective i := P.project_injective i.val.1

theorem cosetRefinement_overBase {P : ProjectedPicture B C} {base : Set (B ↪ C)}
    (hP : P.OverBase base) (carriers : I → Set P.Points)
    (groupOn : Set I → Subgroup G) (keep : Set (P.Index × G)) :
    (P.cosetRefinement carriers groupOn keep).OverBase base :=
  fun i => hP i.val.1

omit [Finite G] in
/-- An old marked carrier is carried to the expected lifted marked carrier. -/
theorem range_chartAt_comp_of_mark {P : ProjectedPicture B C} (carriers : I → Set P.Points)
    (groupOn : Set I → Subgroup G) {j : P.Index} {i : I} {p : A ↪ B}
    (hi : Set.range (P.chart j ∘ p) = carriers i) (g : G) :
    Set.range (CosetPoint.chartAt (H := fun x => groupOn {t | x ∈ carriers t}) (P.chart j) g ∘ p) =
      liftedMark carriers groupOn i g := by
  change Set.range ((fun x => CosetPoint.ofPosition (H := fun y => groupOn {t | y ∈ carriers t}) x g)
      ∘ (P.chart j ∘ p)) = _
  rw [Set.range_comp, hi]
  rfl

end RamseyGroups.ProjectedPicture
