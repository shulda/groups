module

public import Groups.OrderedPictureBase
public import Groups.PartiteStep
public import Groups.PictureShortChords

public section

namespace RamseyGroups.ProjectedPicture

variable {A B C : Type} [Group A] [LinearOrder A] [Group B] [LinearOrder B]
variable [LinearOrder C]

/-- Every ordered group mark is an increasing embedding of its ordered carrier. -/
theorem orderedMarks_increasing : ∀ p ∈ orderedMarks (A := A) (B := B), StrictMono p := by
  rintro _ ⟨e, rfl⟩
  exact e.strictMono

/-- An ordered projection supplies a common linear order on an unordered
sparse picture. Conformality and the absence of induced short cycles give
the two chart conditions needed for planar development. -/
theorem to_finiteSparsePicture (P : ProjectedPicture B C) {r : Nat}
    (horder : ∀ i, StrictMono (P.projectedChart i))
    (hramsey : P.HasRamseyActiveCharts (orderedMarks (A := A)) (Fin r))
    (hoverlap : P.HasAllowedOverlaps (orderedMarks (A := A))) (hconformal : P.Conformal)
    (hshort : ∀ {n : Nat} [NeZero n] (c : Fin n ↪ P.Points), ¬ P.IsShortCycle c) :
    Nonempty (FiniteSparsePicture A B r) := by
  let : Fintype P.Points := Fintype.ofFinite _
  let : LinearOrder P.Points := LinearOrder.lift' (Fintype.equivFin P.Points)
    (Fintype.equivFin P.Points).injective
  refine ⟨{
    Points := P.Points
    Index := P.Index
    pointOrder := projectionOrder P.project
    chart := P.chart
    increasing := fun i => strictMono_projectionOrder (horder i)
    ramsey := ?_
    overlap := hoverlap
    triangles := fun {_ _ _} hxy hyz hxz => hconformal.triangle hxy hyz hxz
    shortCycles := P.shortCyclesHaveChords_of_no_shortCycle hshort
  }⟩
  intro colour
  obtain ⟨i, _, hi⟩ := hramsey colour
  refine ⟨i, fun a b => hi ?_ ?_⟩
  · exact ⟨a.toEmbedding, ⟨a, rfl⟩, rfl⟩
  · exact ⟨b.toEmbedding, ⟨b, rfl⟩, rfl⟩

end RamseyGroups.ProjectedPicture

namespace RamseyGroups.ProjectedPicture

/-- The ordered sparse picture construction with the precise cutoff-five
coset group input. -/
theorem hasFiniteSparsePictures_of_cutoffFive (groups : HasCutoffFiveCosetGroups) :
    HasFiniteSparsePictures := by
  classical
  intro A B _ _ _ _ _ _ r hr
  let patterns := orderedMarks (A := A) (B := B)
  let : Fintype A := Fintype.ofFinite A
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨N, P, hmono, hrP, hoP⟩ :=
    exists_ordered_picture_base patterns orderedMarks_increasing hr
  let base : Set (B ↪ P.Points) := Set.range P.chart
  let : Fintype P.Points := Fintype.ofFinite P.Points
  let order := LinearOrder.lift' (Fintype.equivFin P.Points) (Fintype.equivFin P.Points).injective
  let : LinearOrder P.Points := @projectionOrder P.Points (Fin N) order inferInstance P.project
  have hbase (j : B ↪ P.Points) (_ : j ∈ base) (k : B ↪ P.Points) (_ : k ∈ base) :
      AllowedOverlap patterns (fun a b => j a = k b) := by
    rcases ‹j ∈ base› with ⟨i, rfl⟩
    rcases ‹k ∈ base› with ⟨l, rfl⟩
    exact hoP i l
  have hinc (j : B ↪ P.Points) (hj : j ∈ base) : StrictMono j := by
    obtain ⟨i, rfl⟩ := hj
    exact @strictMono_projectionOrder B P.Points (Fin N) _ order _ P.project
      (P.chart i) (hmono i)
  have hbaseRamsey (colour : Set P.Points → Fin r) : ∃ j ∈ base,
      ∀ p ∈ patterns, ∀ q ∈ patterns, colour (Set.range (j ∘ p)) = colour (Set.range (j ∘ q)) := by
    obtain ⟨i, _, hi⟩ := hrP colour
    exact ⟨P.chart i, ⟨i, rfl⟩, fun p hp q hq => hi ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩⟩
  obtain ⟨Q, hQ, hoQ, hcQ, hsQ, hrQ⟩ := exists_partite_ramsey_picture
    base patterns hbase (compatibleBaseMarks_of_increasing orderedMarks_increasing hinc) hbaseRamsey
  obtain ⟨R, hR, hrR, hoR, hcR, hfR⟩ := Q.exists_sparse_from_separations groups hQ hr hrQ hoQ hcQ hsQ
  exact R.to_finiteSparsePicture (fun i => hinc _ (hR i)) hrR hoR hcR hfR

end RamseyGroups.ProjectedPicture
