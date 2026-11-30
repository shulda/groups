module

public import Groups.OrderedSeed
public import Groups.PictureNormalization

public section

namespace RamseyGroups.ProjectedPicture

variable {A B C : Type}

/-- Increasing charts give a unique parametrization of every marked
footprint in their common ordered base. -/
theorem compatibleBaseMarks_of_increasing [Fintype A]
    [LinearOrder A] [LinearOrder B] [LinearOrder C]
    {patterns : Set (A ↪ B)} (hpatterns : ∀ p ∈ patterns, StrictMono p)
    {base : Set (B ↪ C)} (hbase : ∀ j ∈ base, StrictMono j) :
    CompatibleBaseMarks base patterns := by
  intro j k p q hj hk hp hq he
  exact eq_of_strictMono_of_range_eq ((hbase j hj).comp (hpatterns p hp))
    ((hbase k hk).comp (hpatterns q hq)) he

/-- Finite Ramsey theory supplies an ordered base, and overlap normalization
produces a projected picture with the Ramsey property over that base. -/
theorem exists_ordered_picture_base [Finite A] [Finite B] [LinearOrder A] [LinearOrder B]
    (patterns : Set (A ↪ B)) (hpatterns : ∀ p ∈ patterns, StrictMono p)
    {r : Nat} (hr : 0 < r) :
    ∃ (N : Nat) (P : ProjectedPicture B (Fin N)),
      (∀ i, StrictMono (P.projectedChart i)) ∧
      P.HasRamseyActiveCharts patterns (Fin r) ∧ P.HasAllowedOverlaps patterns := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨N, _, hramsey⟩ := exists_ordered_ramsey_base patterns hpatterns
    (finiteTupleRamsey (Fin r) (Fintype.card A) (Fintype.card B))
  let base : Set (B ↪ Fin N) := { j | StrictMono j }
  let P : ProjectedPicture B (Fin N) := {
    Points := Fin N
    Index := base
    chart := Subtype.val
    active := Set.univ
    project := id
    project_injective i := i.val.injective
  }
  have hP : P.OverBase base := by
    intro i
    exact i.property
  have hcomp := compatibleBaseMarks_of_increasing hpatterns
    (base := base) (fun _ h => h)
  have hPr : P.HasRamseyActiveCharts patterns (Fin r) := by
    intro colour
    obtain ⟨j, hj, hjmono⟩ := hramsey colour
    refine ⟨⟨j, hj⟩, Set.mem_univ _, ?_⟩
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact hjmono p hp q hq
  obtain ⟨Q, hQ, hQr, hQo⟩ := P.exists_normalized hP hcomp hr hPr
  exact ⟨N, Q, fun i => hQ i, hQr, hQo⟩

end RamseyGroups.ProjectedPicture
