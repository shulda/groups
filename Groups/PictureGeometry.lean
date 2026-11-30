module

public import Groups.PictureIteration

@[expose] public section

namespace RamseyGroups.ProjectedPicture

variable {A B C : Type}

def HasAllowedOverlaps (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) : Prop :=
  ∀ i j, AllowedOverlap patterns (fun a b => P.chart i a = P.chart j b)

/-- Every nonempty clique of the picture is covered by one chart. -/
def Conformal (P : ProjectedPicture B C) : Prop :=
  ∀ S : Set P.Points, S.Nonempty → (chartGraph P.chart).IsClique S →
    ∃ i, S ⊆ Set.range (P.chart i)

def Closed (P : ProjectedPicture B C) (patterns : Set (A ↪ B))
    (S : Set P.Points) : Prop :=
  ∀ i, AllowedOverlap.IsAllowedDomain patterns (P.chart i ⁻¹' S)

theorem Closed.inter {P : ProjectedPicture B C} {patterns : Set (A ↪ B)}
    {S T : Set P.Points} (hS : P.Closed patterns S) (hT : P.Closed patterns T) :
    P.Closed patterns (S ∩ T) :=
  fun i => (hS i).inter (hT i)

/-- A closed separation places each whole chart on one side. -/
structure ClosedSeparation (P : ProjectedPicture B C) (patterns : Set (A ↪ B))
    (L R : Set P.Points) : Prop where
  closed_left : P.Closed patterns L
  closed_right : P.Closed patterns R
  covers : L ∪ R = Set.univ
  charts : ∀ i, Set.range (P.chart i) ⊆ L ∨ Set.range (P.chart i) ⊆ R

theorem ClosedSeparation.symm {P : ProjectedPicture B C} {patterns : Set (A ↪ B)}
    {L R : Set P.Points} (h : P.ClosedSeparation patterns L R) :
    P.ClosedSeparation patterns R L :=
  ⟨h.closed_right, h.closed_left, (Set.union_comm _ _).trans h.covers, fun i => (h.charts i).symm⟩

def HasClosedSeparations (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) : Prop :=
  ∀ ⦃x y : P.Points⦄, x ≠ y → ¬ (chartGraph P.chart).Adj x y →
    ∃ L R, P.ClosedSeparation patterns L R ∧ x ∈ L \ R ∧ y ∈ R \ L

theorem closed_preimage_footprint {P : ProjectedPicture B C} {base : Set (B ↪ C)}
    {patterns : Set (A ↪ B)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) {s : Set C} (hs : s ∈ baseFootprints base patterns) :
    P.Closed patterns (P.project ⁻¹' s) := by
  obtain ⟨k, hk, p, hp, rfl⟩ := hs
  intro i
  exact AllowedOverlap.allowed_preimage_marked_range
    (hbase (P.projectedChart i) (hP i) k hk) hp

end RamseyGroups.ProjectedPicture
