module

public import Groups.OverlapClosure
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace RamseyGroups.AllowedOverlap

universe u v w z

variable {A : Type u} {B : Type v} {marks : Set (A ↪ B)}

/-- The intersection of all allowed domains containing a given set. -/
def domainClosure (marks : Set (A ↪ B)) (S : Set B) : Set B :=
  {x | ∀ D : Set B, IsAllowedDomain marks D → S ⊆ D → x ∈ D}

theorem subset_domainClosure (S : Set B) : S ⊆ domainClosure marks S :=
  fun _ h _ _ hSD => hSD h

theorem domainClosure_subset {D S : Set B} (hD : IsAllowedDomain marks D) (hSD : S ⊆ D) :
    domainClosure marks S ⊆ D :=
  fun _ h => h D hD hSD

theorem allowed_domainClosure [Finite B] (S : Set B) :
    IsAllowedDomain marks (domainClosure marks S) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let F : Finset (Set B) := Finset.univ.filter (fun D => IsAllowedDomain marks D ∧ S ⊆ D)
  have he : domainClosure marks S = {x | ∀ D ∈ F, x ∈ D} := by
    ext x
    simp [F, domainClosure]
  rw [he]
  exact allowed_finite_intersection F id (fun D hD => (Finset.mem_filter.mp hD).2.1)

/-- The image of a set under an overlap, viewed as a binary relation. -/
def image (R : B → B → Prop) (D : Set B) : Set B :=
  {y | ∃ x ∈ D, R x y}

theorem allowed_image {R : B → B → Prop} (hR : AllowedOverlap marks R)
    {D : Set B} (hD : IsAllowedDomain marks D) :
    IsAllowedDomain marks (image R D) := by
  have hh := ((hR.restrict_left hD).symm).allowed_domain_of_graph
  have he : {x | ∃ y, y ∈ D ∧ R y x} = image R D := by rfl
  change IsAllowedDomain marks {x | ∃ y, y ∈ D ∧ R y x} at hh
  exact he ▸ hh

theorem image_mono (R : B → B → Prop) : Monotone (image R) :=
  fun _ _ h _ ⟨x, hx, hxy⟩ => ⟨x, h hx, hxy⟩

/-- An allowed domain cut on the range side also gives an allowed restriction. -/
theorem restrict_right {D : Set B} {R : B → B → Prop}
    (hR : AllowedOverlap marks R) (hD : IsAllowedDomain marks D) :
    AllowedOverlap marks (fun x y => y ∈ D ∧ R x y) :=
  (hR.symm.restrict_left hD).symm

/-- An allowed overlap transports closure within its domain to closure of
the corresponding image subset. -/
theorem image_domainClosure [Finite B] {R : B → B → Prop}
    (hR : AllowedOverlap marks R) {S : Set B} (hS : S ⊆ {x | ∃ y, R x y}) :
    image R (domainClosure marks S) = domainClosure marks (image R S) := by
  apply Set.Subset.antisymm
  · intro y hy D hD hSD
    obtain ⟨x, hx, hxy⟩ := hy
    have hS' : S ⊆ image (fun y x => R x y) D := by
      intro t ht
      obtain ⟨u, hu⟩ := hS ht
      exact ⟨u, hSD ⟨t, ht, hu⟩, hu⟩
    obtain ⟨z, hz, hzx⟩ := domainClosure_subset (hR.symm.allowed_image hD) hS' hx
    exact hR.unique_coordinates.1 hzx hxy ▸ hz
  · exact domainClosure_subset (hR.allowed_image (allowed_domainClosure S))
      (image_mono R (subset_domainClosure S))

/-- The first coordinate of the full overlap of two charts determines the second. -/
theorem chart_graph_unique {X : Type w} (j k : B ↪ X) {a b c : B}
    (hab : j a = k b) (hac : j a = k c) : b = c :=
  k.injective (hab.symm.trans hac)

/-- A pair of charts agrees on a set when the full overlap on its closure
is an allowed map and covers the whole closure. -/
structure AgreesOn {X : Type w} (j k : B ↪ X)
    (marks : Set (A ↪ B)) (S : Set X) : Prop where
  allowed : AllowedOverlap marks
    (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b)
  covers : ∀ a ∈ domainClosure marks (j ⁻¹' S), ∃ b, j a = k b

theorem AgreesOn.range_closure [Finite B] {X : Type w} {j k : B ↪ X} {S : Set X}
    (h : AgreesOn j k marks S) (hSj : S ⊆ Set.range j) (hSk : S ⊆ Set.range k) :
    image (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b)
      (domainClosure marks (j ⁻¹' S)) = domainClosure marks (k ⁻¹' S) := by
  have hin : j ⁻¹' S ⊆ {a | ∃ b, a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b} := by
    intro a ha
    obtain ⟨b, hb⟩ := hSk ha
    exact ⟨b, subset_domainClosure (j ⁻¹' S) ha, hb.symm⟩
  have he : image (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b)
      (j ⁻¹' S) = k ⁻¹' S := by
    ext b
    constructor
    · rintro ⟨a, ha, _, hab⟩
      change j a ∈ S at ha
      change k b ∈ S
      exact hab ▸ ha
    · intro hb
      obtain ⟨a, ha⟩ := hSj hb
      have hmem : a ∈ j ⁻¹' S := by
        change j a ∈ S
        exact ha.symm ▸ hb
      exact ⟨a, hmem, subset_domainClosure (j ⁻¹' S) hmem, ha⟩
  rw [h.allowed.image_domainClosure hin, he]

theorem AgreesOn.image_closure [Finite B] {X : Type w} {j k : B ↪ X} {S : Set X}
    (h : AgreesOn j k marks S) (hSj : S ⊆ Set.range j) (hSk : S ⊆ Set.range k) :
    j '' domainClosure marks (j ⁻¹' S) = k '' domainClosure marks (k ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := h.covers a ha
    have hm : b ∈ image (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b)
        (domainClosure marks (j ⁻¹' S)) := ⟨a, ha, ha, hb⟩
    rw [h.range_closure hSj hSk] at hm
    exact ⟨b, hm, hb.symm⟩
  · rintro ⟨b, hb, rfl⟩
    rw [← h.range_closure hSj hSk] at hb
    obtain ⟨a, ha, _, hab⟩ := hb
    exact ⟨a, ha, hab⟩

theorem AgreesOn.refl [Finite B] {X : Type w} (j : B ↪ X) (S : Set X) :
    AgreesOn j j marks S := by
  constructor
  · have he : (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = j b) =
        (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ a = b) := by
      funext a b
      exact propext (and_congr_right (fun _ => j.injective.eq_iff))
    rw [he]
    exact allowed_domainClosure _
  · intro a _
    exact ⟨a, rfl⟩

theorem AgreesOn.symm [Finite B] {X : Type w} {j k : B ↪ X} {S : Set X}
    (h : AgreesOn j k marks S) (hSj : S ⊆ Set.range j) (hSk : S ⊆ Set.range k) :
    AgreesOn k j marks S := by
  have hc := h.image_closure hSj hSk
  constructor
  · have he : (fun a b => a ∈ domainClosure marks (k ⁻¹' S) ∧ k a = j b) =
        (fun a b => b ∈ domainClosure marks (j ⁻¹' S) ∧ j b = k a) := by
      funext a b
      apply propext
      constructor
      · rintro ⟨ha, he⟩
        have hm : k a ∈ j '' domainClosure marks (j ⁻¹' S) :=
          hc.symm ▸ ⟨a, ha, rfl⟩
        obtain ⟨x, hx, hx'⟩ := hm
        exact ⟨j.injective (hx'.trans he) ▸ hx, he.symm⟩
      · rintro ⟨hb, he⟩
        have hm : j b ∈ k '' domainClosure marks (k ⁻¹' S) :=
          hc ▸ ⟨b, hb, rfl⟩
        obtain ⟨x, hx, hx'⟩ := hm
        exact ⟨k.injective (hx'.trans he) ▸ hx, he.symm⟩
    rw [he]
    exact h.allowed.symm
  · intro a ha
    have hm : k a ∈ j '' domainClosure marks (j ⁻¹' S) :=
      hc.symm ▸ ⟨a, ha, rfl⟩
    obtain ⟨b, _, hb⟩ := hm
    exact ⟨b, hb.symm⟩

theorem AgreesOn.trans [Finite B] {X : Type w} {j k l : B ↪ X} {S : Set X}
    (h₁ : AgreesOn j k marks S) (h₂ : AgreesOn k l marks S)
    (hSj : S ⊆ Set.range j) (hSk : S ⊆ Set.range k) :
    AgreesOn j l marks S := by
  have hc := h₁.image_closure hSj hSk
  have move (a b : B) (ha : a ∈ domainClosure marks (j ⁻¹' S)) (hab : j a = k b) :
      b ∈ domainClosure marks (k ⁻¹' S) := by
    have hm : k b ∈ k '' domainClosure marks (k ⁻¹' S) := hc ▸ ⟨a, ha, hab⟩
    obtain ⟨x, hx, hxb⟩ := hm
    exact k.injective hxb ▸ hx
  constructor
  · have he : (fun a c => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = l c) =
        (fun a c => ∃ b, (a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b) ∧
          (b ∈ domainClosure marks (k ⁻¹' S) ∧ k b = l c)) := by
      funext a c
      apply propext
      constructor
      · rintro ⟨ha, hac⟩
        obtain ⟨b, hab⟩ := h₁.covers a ha
        exact ⟨b, ⟨ha, hab⟩, move a b ha hab, hab.symm.trans hac⟩
      · rintro ⟨b, ⟨ha, hab⟩, _, hbc⟩
        exact ⟨ha, hab.trans hbc⟩
    rw [he]
    exact h₁.allowed.comp h₂.allowed
  · intro a ha
    obtain ⟨b, hab⟩ := h₁.covers a ha
    obtain ⟨c, hbc⟩ := h₂.covers b (move a b ha hab)
    exact ⟨c, hab.trans hbc⟩

/-- A common entire mark forces agreement on each subset of that carrier. -/
theorem agreesOn_of_common_mark [Finite B] {X : Type w}
    {j k : B ↪ X} {p q : A ↪ B} (hp : p ∈ marks) (hq : q ∈ marks)
    (hcommon : ∀ a, j (p a) = k (q a)) {S : Set X}
    (hS : S ⊆ Set.range (fun a => j (p a))) : AgreesOn j k marks S := by
  have hpre : j ⁻¹' S ⊆ Set.range p := by
    intro x hx
    obtain ⟨a, ha⟩ := hS hx
    exact ⟨a, j.injective ha⟩
  have hsubset := domainClosure_subset (allowed_domain_of_mark hp) hpre
  constructor
  · have he : (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b) =
        (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧
          ∃ x, p x = a ∧ q x = b) := by
      funext a b
      apply propext
      constructor
      · rintro ⟨ha, hab⟩
        obtain ⟨x, rfl⟩ := hsubset ha
        exact ⟨ha, x, rfl, k.injective ((hcommon x).symm.trans hab)⟩
      · rintro ⟨ha, x, rfl, rfl⟩
        exact ⟨ha, hcommon x⟩
    rw [he]
    exact (AllowedOverlap.mark p q hp hq).restrict_left (allowed_domainClosure _)
  · intro a ha
    obtain ⟨x, rfl⟩ := hsubset ha
    exact ⟨q x, hcommon x⟩

/-- Agreement on the actual intersection of two charts makes the entire
overlap allowed. -/
theorem AgreesOn.full_overlap {X : Type w} {j k : B ↪ X}
    (h : AgreesOn j k marks (Set.range j ∩ Set.range k)) :
    AllowedOverlap marks (fun a b => j a = k b) := by
  have he : (fun a b => a ∈ domainClosure marks (j ⁻¹' (Set.range j ∩ Set.range k)) ∧ j a = k b) =
      (fun a b => j a = k b) := by
    funext a b
    apply propext
    exact ⟨And.right, fun hab =>
      ⟨subset_domainClosure _ ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩⟩, hab⟩⟩
  rw [← he]
  exact h.allowed

end RamseyGroups.AllowedOverlap
