module

public import Groups.Ordered.Transfer

@[expose] public section

namespace RamseyGroups

/-- A finite family of marked tables, developed faithfully in a group. -/
structure DevelopedRamseyPicture (A B : Type)
    [Group A] [LinearOrder A] [Group B] [LinearOrder B] (r : ℕ) where
  Points : Type
  Index : Type
  Ambient : Type
  [finiteIndex : Finite Index]
  [pointOrder : LinearOrder Points]
  [ambientGroup : Group Ambient]
  chart : Index → B ↪ Points
  increasing : ∀ i, StrictMono (chart i)
  ramsey : HasRamseyCharts (A := A) chart r
  pointMap : Points ↪ Ambient
  hom : Index → B →* Ambient
  locates : ∀ i b, hom i b = pointMap (chart i b)

/-- The sparse picture and development steps together supply developed Ramsey pictures. -/
def HasDevelopedRamseyPictures : Prop :=
  ∀ (A B : Type) [Group A] [LinearOrder A] [Finite A]
    [Group B] [LinearOrder B] [Finite B] (r : ℕ), 0 < r →
    Nonempty (DevelopedRamseyPicture A B r)

/-- The finite transfer step applied to any finite family of marked subgroup embeddings. -/
def HasFiniteFamilyTransfer : Prop :=
  ∀ (A B D I : Type) [Group A] [LinearOrder A] [Finite A]
    [Group B] [LinearOrder B] [Finite B] [Group D] [Finite I]
    (hom : I → B →* D) (injective : ∀ i, Function.Injective (hom i))
    (r : ℕ), 0 < r →
    ∃ (C : Type) (_ : Group C) (_ : Finite C),
      Nonempty (ChartTransfer (A := A) (C := C) (fun i => ⟨hom i, injective i⟩) r)

/-- Developed pictures and finite family transfer give the ordered finite-group Ramsey property. -/
theorem finiteOrderedGroupRamsey_of_development_and_transfer
    (pictures : HasDevelopedRamseyPictures) (transfer : HasFiniteFamilyTransfer) :
    FiniteOrderedGroupRamsey := by
  intro A B _ _ _ _ _ _ r hr
  obtain ⟨picture⟩ := pictures A B r hr
  let : Finite picture.Index := picture.finiteIndex
  let : LinearOrder picture.Points := picture.pointOrder
  let : Group picture.Ambient := picture.ambientGroup
  have injective (i : picture.Index) : Function.Injective (picture.hom i) := by
    intro a b hab
    apply (picture.chart i).injective
    apply picture.pointMap.injective
    simpa only [← picture.locates] using hab
  obtain ⟨C, groupC, finiteC, ⟨host⟩⟩ :=
    transfer A B picture.Ambient picture.Index picture.hom injective r hr
  let : Group C := groupC
  let : Finite C := finiteC
  obtain ⟨i, _⟩ := picture.ramsey (fun _ => ⟨0, hr⟩)
  let : Nonempty picture.Points := ⟨picture.chart i 1⟩
  have chart_eq :
      (fun i : picture.Index => (⟨picture.hom i, injective i⟩ : B ↪ picture.Ambient)) =
        fun i => (picture.chart i).trans picture.pointMap := by
    funext j
    ext b
    exact picture.locates j b
  rw [chart_eq] at host
  obtain ⟨order, arrow⟩ := hasRamseyArrow_of_transfer hr picture.increasing picture.ramsey
    (host.restrictLabels picture.pointMap)
  exact ⟨C, groupC, order, finiteC, arrow⟩

end RamseyGroups
