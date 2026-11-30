module

public import Groups.Ordered.Ramsey
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Range

@[expose] public section

namespace RamseyGroups

variable {D C I : Type} [Group D] [Group C]

/-- The finite-family transfer stated for subgroups of a fixed ambient group. -/
structure SubgroupTransfer (table : I → Subgroup D) (marks : Set (Subgroup D)) (r : ℕ) where
  label : C → D
  Lifts : I → Type
  lift : ∀ i, Lifts i → table i →* C
  agrees : ∀ i e (b : table i), label (lift i e b) = b
  synchronize :
    ∀ colour : Set C → Fin r,
      ∃ (chosen : ∀ i, Lifts i) (readback : Set D → Fin r),
        ∀ (i : I) (H : Subgroup D), H ∈ marks → ∀ h : H ≤ table i,
          colour (Set.range (lift i (chosen i) ∘ Subgroup.inclusion h)) = readback (H : Set D)

/-- The finite-family transfer assertion with tables and marks given by subgroups. -/
def HasSubgroupFamilyTransfer : Prop :=
  ∀ (D I : Type) [Group D] [Finite I]
    (table : I → Subgroup D) (marks : Set (Subgroup D)),
    (∀ i, Finite (table i)) → marks.Finite →
      (∀ H ∈ marks, ∃ i, H ≤ table i) →
        ∀ r : ℕ, 0 < r → ∃ (C : Type) (_ : Group C) (_ : Finite C),
          Nonempty (SubgroupTransfer (C := C) table marks r)

private theorem range_lift_of_inclusion {A B : Type} [Group A] [Group B]
    (f : A →* B) (g : B →* D) (k : g.range →* C)
    (h : (g.comp f).range ≤ g.range) :
    Set.range (k ∘ Subgroup.inclusion h) = Set.range (k ∘ g.rangeRestrict ∘ f) := by
  ext c
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := x.property
    exact ⟨a, (congrArg k (Subtype.ext ha)).trans hx⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨g (f a), a, rfl⟩, ha⟩

/-- Translating tables to their ranges gives the form used for ordered groups. -/
theorem hasFiniteFamilyTransfer_of_subgroupTransfer (transfer : HasSubgroupFamilyTransfer) :
    HasFiniteFamilyTransfer := by
  intro A B D I _ _ _ _ _ _ _ _ hom injective r hr
  let mark (p : I × OrderedGroupEmbedding A B) :=
    ((hom p.1).comp p.2.toMonoidHom).range
  let marks := Set.range mark
  let : Finite (OrderedGroupEmbedding A B) := Finite.of_injective
    (fun f : OrderedGroupEmbedding A B => (f : A → B)) DFunLike.coe_injective
  have covered (H : Subgroup D) (hH : H ∈ marks) : ∃ i, H ≤ (hom i).range := by
    obtain ⟨⟨i, e⟩, rfl⟩ := hH
    exact ⟨i, fun _ ⟨a, ha⟩ => ⟨e a, ha⟩⟩
  obtain ⟨C, groupC, finiteC, ⟨result⟩⟩ :=
    transfer D I (fun i => (hom i).range) marks
      (fun i => Finite.of_surjective (hom i).rangeRestrict (hom i).rangeRestrict_surjective)
      (Set.finite_range mark) covered r hr
  let : Group C := groupC
  let : Finite C := finiteC
  refine ⟨C, groupC, finiteC, ⟨{
    label := result.label
    Lifts := result.Lifts
    lift := fun i e => (result.lift i e).comp (hom i).rangeRestrict
    agrees := fun i e b => result.agrees i e ((hom i).rangeRestrict b)
    synchronize := ?_ }⟩⟩
  intro colour
  obtain ⟨chosen, readback, synchronized⟩ := result.synchronize colour
  refine ⟨chosen, readback, ?_⟩
  intro i e
  have inclusion : (mark (i, e)) ≤ (hom i).range := fun _ ⟨a, ha⟩ => ⟨e a, ha⟩
  have equalRanges := range_lift_of_inclusion e.toMonoidHom (hom i)
    (result.lift i (chosen i)) inclusion
  have sameColour := synchronized i (mark (i, e)) ⟨(i, e), rfl⟩ inclusion
  rw [equalRanges] at sameColour
  exact sameColour

end RamseyGroups
