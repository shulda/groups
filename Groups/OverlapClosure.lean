module

public import Groups.Overlap
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace RamseyGroups

universe u v w z

namespace AllowedOverlap

variable {A : Type u} {B : Type v} {marks : Set (A ↪ B)}

/-- Both coordinates of an allowed overlap uniquely determine each other. -/
theorem unique_coordinates {R : B → B → Prop} (hR : AllowedOverlap marks R) :
    (∀ ⦃x y z⦄, R x y → R x z → y = z) ∧
    (∀ ⦃x y z⦄, R x z → R y z → x = y) := by
  induction hR with
  | empty =>
      exact ⟨by intro x y z h; contradiction, by intro x y z h; contradiction⟩
  | identity =>
      exact ⟨by intro x y z h h'; exact h.symm.trans h',
        by intro x y z h h'; exact h.trans h'.symm⟩
  | mark p q _ _ =>
      constructor
      · rintro x y z ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact congrArg q (p.injective (ha.trans hb.symm))
      · rintro x y z ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact congrArg p (q.injective (ha.trans hb.symm))
  | comp _ _ ihR ihS =>
      constructor
      · rintro x y z ⟨a, hxa, hay⟩ ⟨b, hxb, hbz⟩
        obtain rfl := ihR.1 hxa hxb
        exact ihS.1 hay hbz
      · rintro x y z ⟨a, hxa, haz⟩ ⟨b, hyb, hbz⟩
        obtain rfl := ihS.2 haz hbz
        exact ihR.2 hxa hyb
  | symm _ ihR =>
      constructor
      · intro x y z hy hz
        exact ihR.2 hy hz
      · intro x y z hx hy
        exact ihR.1 hx hy

/-- An allowed domain is one whose partial identity occurs as an allowed overlap. -/
def IsAllowedDomain (marks : Set (A ↪ B)) (D : Set B) : Prop :=
  AllowedOverlap marks (fun x y => x ∈ D ∧ x = y)

theorem allowed_univ : IsAllowedDomain marks (Set.univ : Set B) := by
  have he : (fun x y : B => x ∈ (Set.univ : Set B) ∧ x = y) = (fun x y => x = y) := by
    funext x y
    simp
  unfold IsAllowedDomain
  rw [he]
  exact AllowedOverlap.identity

theorem allowed_empty : IsAllowedDomain marks (∅ : Set B) := by
  have he : (fun x y : B => x ∈ (∅ : Set B) ∧ x = y) = (fun _ _ => False) := by
    funext x y
    simp
  unfold IsAllowedDomain
  rw [he]
  exact AllowedOverlap.empty

theorem allowed_domain_of_graph {R : B → B → Prop} (hR : AllowedOverlap marks R) :
    IsAllowedDomain marks {x | ∃ y, R x y} := by
  have he : (fun x y => ∃ z, R x z ∧ R y z) =
      (fun x y => (∃ z, R x z) ∧ x = y) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨z, hx, hy⟩
      exact ⟨⟨z, hx⟩, hR.unique_coordinates.2 hx hy⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨z, hz, hz⟩
  change AllowedOverlap marks (fun x y => (∃ z, R x z) ∧ x = y)
  rw [← he]
  exact hR.comp hR.symm

theorem allowed_domain_of_mark {p : A ↪ B} (hp : p ∈ marks) :
    IsAllowedDomain marks (Set.range p) := by
  have he : {x | ∃ y, ∃ a : A, p a = x ∧ p a = y} = Set.range p := by
    ext x
    constructor
    · rintro ⟨y, a, hx, hy⟩
      exact ⟨a, hx⟩
    · rintro ⟨a, rfl⟩
      exact ⟨p a, a, rfl, rfl⟩
  rw [← he]
  exact (AllowedOverlap.mark p p hp hp).allowed_domain_of_graph

theorem IsAllowedDomain.inter {D E : Set B}
    (hD : IsAllowedDomain marks D) (hE : IsAllowedDomain marks E) :
    IsAllowedDomain marks (D ∩ E) := by
  have he : (fun x y : B => ∃ z : B, (x ∈ D ∧ x = z) ∧ (z ∈ E ∧ z = y)) =
      (fun x y => x ∈ D ∩ E ∧ x = y) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨z, ⟨hx, rfl⟩, hz, hzy⟩
      exact ⟨⟨hx, hz⟩, hzy⟩
    · rintro ⟨⟨hx, hy⟩, rfl⟩
      exact ⟨x, ⟨hx, rfl⟩, hy, rfl⟩
  unfold IsAllowedDomain
  rw [← he]
  exact AllowedOverlap.comp hD hE

theorem allowed_finite_intersection {I : Type w} (F : Finset I) (D : I → Set B)
    (hD : ∀ i ∈ F, IsAllowedDomain marks (D i)) :
    IsAllowedDomain marks {x | ∀ i ∈ F, x ∈ D i} := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (allowed_univ (marks := marks))
  | @insert i F hi ih =>
      have he : {x | ∀ j ∈ insert i F, x ∈ D j} =
          D i ∩ {x | ∀ j ∈ F, x ∈ D j} := by
        ext x
        simp
      rw [he]
      exact (hD i (Finset.mem_insert_self i F)).inter
        (ih (fun j hj => hD j (Finset.mem_insert_of_mem hj)))

theorem allowed_iInter {I : Type w} [Fintype I] (D : I → Set B)
    (hD : ∀ i, IsAllowedDomain marks (D i)) :
    IsAllowedDomain marks {x | ∀ i, x ∈ D i} := by
  simpa using allowed_finite_intersection Finset.univ D (fun i _ => hD i)

/-- Restrict an overlap on the left to an allowed domain. -/
theorem restrict_left {D : Set B} {R : B → B → Prop}
    (hR : AllowedOverlap marks R) (hD : IsAllowedDomain marks D) :
    AllowedOverlap marks (fun x y => x ∈ D ∧ R x y) := by
  have he : (fun x y => ∃ z : B, (x ∈ D ∧ x = z) ∧ R z y) =
      (fun x y => x ∈ D ∧ R x y) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨z, ⟨hx, rfl⟩, hz⟩
      exact ⟨hx, hz⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x, ⟨hx, rfl⟩, hy⟩
  rw [← he]
  exact AllowedOverlap.comp hD hR

/-- The preimage of a marked domain in any overlapping chart is allowed. -/
theorem allowed_preimage_marked_range {X : Type z} {j k : B ↪ X} {p : A ↪ B}
    (hk : AllowedOverlap marks (fun x y => j x = k y)) (hp : p ∈ marks) :
    IsAllowedDomain marks (j ⁻¹' Set.range (fun a => k (p a))) := by
  have h := (hk.symm.restrict_left (allowed_domain_of_mark hp)).symm.allowed_domain_of_graph
  have he : {x | ∃ y, y ∈ Set.range p ∧ j x = k y} =
      j ⁻¹' Set.range (fun a => k (p a)) := by
    ext x
    change (∃ y, y ∈ Set.range p ∧ j x = k y) ↔ ∃ a, k (p a) = j x
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, hy⟩
      exact ⟨a, hy.symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨p a, ⟨a, rfl⟩, ha.symm⟩
  rwa [← he]

/-- Intersect equally labelled overlap maps from several coordinates. Agreement
on common domains is what ensures that this is a restriction of one of them. -/
theorem coordinate_intersection {I : Type w} [Fintype I] [Nonempty I]
    (R : I → B → B → Prop) (hR : ∀ i, AllowedOverlap marks (R i))
    (hagrees : ∀ ⦃i j x y z⦄, R i x y → R j x z → y = z) :
    AllowedOverlap marks (fun x y => ∀ i, R i x y) := by
  let i₀ : I := Classical.choice inferInstance
  have hD : IsAllowedDomain marks {x | ∀ i, ∃ y, R i x y} :=
    allowed_iInter (fun i => {x | ∃ y, R i x y}) (fun i => (hR i).allowed_domain_of_graph)
  have he : (fun x y => (∀ i, ∃ z, R i x z) ∧ R i₀ x y) =
      (fun x y => ∀ i, R i x y) := by
    funext x y
    apply propext
    constructor
    · intro h i
      obtain ⟨z, hz⟩ := h.1 i
      exact (hagrees hz h.2) ▸ hz
    · intro h
      exact ⟨fun i => ⟨y, h i⟩, h i₀⟩
  rw [← he]
  exact (hR i₀).restrict_left hD

end AllowedOverlap
end RamseyGroups
