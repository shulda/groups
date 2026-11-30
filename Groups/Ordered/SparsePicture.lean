module

public import Groups.Development.ShortCycles
public import Groups.Development.Tables
public import Groups.Ordered.Ramsey
public import Groups.Overlap
import Groups.PictureRamsey

@[expose] public section

namespace RamseyGroups

variable {A B X I : Type} [Group A] [LinearOrder A] [Group B] [LinearOrder B]

/-- Two points lie together in at least one of the charts. -/
def SharesChart (chart : I → B ↪ X) (x y : X) : Prop :=
  ∃ (i : I) (a b : B), chart i a = x ∧ chart i b = y

/-- The marked source embeddings used to control overlaps. -/
def orderedMarks : Set (A ↪ B) :=
  Set.range (OrderedGroupEmbedding.toEmbedding : OrderedGroupEmbedding A B → A ↪ B)

/-- The part of a sparse picture used in the ordered group proof. -/
structure FiniteSparsePicture (A B : Type)
    [Group A] [LinearOrder A] [Group B] [LinearOrder B] (r : ℕ) where
  Points : Type
  Index : Type
  [finitePoints : Finite Points]
  [finiteIndex : Finite Index]
  [pointOrder : LinearOrder Points]
  chart : Index → B ↪ Points
  increasing : ∀ i, StrictMono (chart i)
  ramsey : HasRamseyCharts (A := A) chart r
  overlap : ∀ i j,
    AllowedOverlap (orderedMarks (A := A) (B := B)) (fun a b => chart i a = chart j b)
  triangles : ∀ ⦃x y z⦄, SharesChart chart x y → SharesChart chart y z →
    SharesChart chart x z →
    ∃ (i : Index) (a b c : B), chart i a = x ∧ chart i b = y ∧ chart i c = z
  shortCycles : ShortCyclesHaveChords (SharesChart chart)

/-- The one-order instance of the sparse picture theorem. -/
def HasFiniteSparsePictures : Prop :=
  ∀ (A B : Type) [Group A] [LinearOrder A] [Finite A]
    [Group B] [LinearOrder B] [Finite B] (r : ℕ), 0 < r →
    Nonempty (FiniteSparsePicture A B r)

/-- The planar development theorem for compatible group tables. -/
def HasPlanarDevelopment : Prop :=
  ∀ (I : Type) [Finite I] (G : I → Type) [∀ i, Group (G i)] (X : Type) [Finite X]
    (tables : MultiplicationTables I G X), tables.TrianglesCovered →
    ShortCyclesHaveChords tables.SharesTable → Function.Injective tables.generator

namespace FiniteSparsePicture

variable {r : ℕ} (picture : FiniteSparsePicture A B r)

theorem compatible (i j : picture.Index) :
    SubgroupCompatible (fun a b => picture.chart i a = picture.chart j b) := by
  apply compatible_overlap_of_allowed _ (picture.overlap i j)
  rintro p ⟨f, rfl⟩
  exact ⟨f.toMonoidHom, rfl⟩

/-- A Ramsey subfamily can be selected in a single identity fibre. -/
theorem exists_identity_class (hr : 0 < r) :
    ∃ identity : picture.Points, ∀ colour : Set picture.Points → Fin r,
      ∃ i : picture.Index, picture.chart i 1 = identity ∧
        ∀ a b : OrderedGroupEmbedding A B,
          colour (Set.range (picture.chart i ∘ a)) =
            colour (Set.range (picture.chart i ∘ b)) := by
  let marks (i : picture.Index) : Set (Set picture.Points) :=
    {s | ∃ e : OrderedGroupEmbedding A B, Set.range (picture.chart i ∘ e) = s}
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have compatible_marks : ∀ ⦃i j s⦄, s ∈ marks i → s ∈ marks j →
      picture.chart i 1 = picture.chart j 1 := by
    rintro i j s ⟨e, he⟩ ⟨f, hf⟩
    have mem : picture.chart i 1 ∈ Set.range (picture.chart j ∘ f) := by
      rw [hf, ← he]
      exact ⟨1, by simp only [Function.comp_apply, OrderedGroupEmbedding.map_one]⟩
    obtain ⟨a, ha⟩ := mem
    exact (picture.compatible i j).one ha.symm
  have ramsey_marks : ∀ colour : Set picture.Points → Fin r,
      ∃ i, MarksMonochromatic marks colour i := by
    intro colour
    obtain ⟨i, hi⟩ := picture.ramsey colour
    refine ⟨i, ?_⟩
    rintro s t ⟨a, rfl⟩ ⟨b, rfl⟩
    exact hi a b
  obtain ⟨identity, hidentity⟩ :=
    exists_ramsey_class marks (fun i => picture.chart i 1) compatible_marks ramsey_marks
  refine ⟨identity, fun colour => ?_⟩
  obtain ⟨i, hi, mono⟩ := hidentity colour
  exact ⟨i, hi, fun a b => mono ⟨a, rfl⟩ ⟨b, rfl⟩⟩

/-- Restrict to one identity fibre and develop the selected tables. -/
theorem exists_development (picture : FiniteSparsePicture A B r)
    (development : HasPlanarDevelopment) (hr : 0 < r) :
    Nonempty (DevelopedRamseyPicture A B r) := by
  classical
  obtain ⟨identity, sameIdentity⟩ := picture.exists_identity_class hr
  let : LinearOrder picture.Points := picture.pointOrder
  let : Finite picture.Points := picture.finitePoints
  let : Finite picture.Index := picture.finiteIndex
  let Ind := {i : picture.Index // picture.chart i 1 = identity}
  let Pts := {x : picture.Points // ∃ (i : Ind) (b : B), picture.chart i b = x}
  let entry (i : Ind) : B ↪ Pts :=
    ⟨fun b => ⟨picture.chart i b, i, b, rfl⟩,
      fun _ _ h => (picture.chart i).injective (congrArg Subtype.val h)⟩
  obtain ⟨first, hfirst, _⟩ := sameIdentity (fun _ => ⟨0, hr⟩)
  let tables : MultiplicationTables Ind (fun _ => B) Pts :=
    { entry := entry
      identity := ⟨identity, ⟨first, hfirst⟩, 1, hfirst⟩
      entry_one := fun i => Subtype.ext i.property
      covers := by
        rintro ⟨x, i, b, hb⟩
        exact ⟨i, b, Subtype.ext hb⟩
      mul_compatible := fun i j _ _ _ _ ha hb =>
        Subtype.ext ((picture.compatible i j).mul
          (congrArg Subtype.val ha) (congrArg Subtype.val hb))
      inv_compatible := fun i j _ _ ha =>
        Subtype.ext ((picture.compatible i j).inv (congrArg Subtype.val ha)) }
  have can_restrict (i : picture.Index) (x : Pts) (a : B) (ha : picture.chart i a = x) :
      picture.chart i 1 = identity := by
    obtain ⟨j, b, hb⟩ := x.property
    exact ((picture.compatible i j).one (ha.trans hb.symm)).trans j.property
  have shares (x y : Pts) : tables.SharesTable x y ↔ SharesChart picture.chart x y := by
    constructor
    · rintro ⟨i, a, b, ha, hb⟩
      exact ⟨i, a, b, congrArg Subtype.val ha, congrArg Subtype.val hb⟩
    · rintro ⟨i, a, b, ha, hb⟩
      exact ⟨⟨i, can_restrict i x a ha⟩, a, b, Subtype.ext ha, Subtype.ext hb⟩
  have triangles : tables.TrianglesCovered := by
    intro x y z xy yz xz
    obtain ⟨i, a, b, c, ha, hb, hc⟩ :=
      picture.triangles ((shares x y).mp xy) ((shares y z).mp yz) ((shares x z).mp xz)
    exact ⟨⟨i, can_restrict i x a ha⟩, a, b, c, Subtype.ext ha, Subtype.ext hb, Subtype.ext hc⟩
  have shortCycles : ShortCyclesHaveChords tables.SharesTable := by
    have relation :
        tables.SharesTable = fun (x y : Pts) => SharesChart picture.chart x.val y.val := by
      funext x y
      exact propext (shares x y)
    rw [relation]
    exact picture.shortCycles.comap Subtype.val Subtype.val_injective
  have faithful := development Ind (fun _ => B) Pts tables triangles shortCycles
  refine ⟨{
    Points := Pts
    Index := Ind
    Ambient := tables.Presentation
    chart := entry
    increasing := fun i => picture.increasing i
    ramsey := ?_
    pointMap := ⟨tables.generator, faithful⟩
    hom := tables.tableHom
    locates := fun _ _ => rfl }⟩
  intro colour
  let extended (s : Set picture.Points) : Fin r := colour (Subtype.val ⁻¹' s)
  obtain ⟨i, hi, mono⟩ := sameIdentity extended
  refine ⟨⟨i, hi⟩, fun a b => ?_⟩
  have pullback (e : OrderedGroupEmbedding A B) :
      Subtype.val ⁻¹' Set.range (picture.chart i ∘ e) =
        Set.range (entry (⟨i, hi⟩ : Ind) ∘ e) := by
    ext p
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  simpa only [extended, pullback] using mono a b

end FiniteSparsePicture

theorem finiteOrderedGroupRamsey_of_sparsePictures
    (pictures : HasFiniteSparsePictures) (development : HasPlanarDevelopment)
    (transfer : HasFiniteFamilyTransfer) : FiniteOrderedGroupRamsey := by
  apply finiteOrderedGroupRamsey_of_development_and_transfer _ transfer
  intro A B _ _ _ _ _ _ r hr
  obtain ⟨picture⟩ := pictures A B r hr
  exact picture.exists_development development hr

end RamseyGroups
