module

public import Groups.PictureGeometry
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod

@[expose] public section

namespace RamseyGroups

namespace AllowedOverlap

variable {A B : Type} {patterns : Set (A ↪ B)}

/-- Pull an allowed domain back along a partial overlap. -/
theorem allowed_preimage_of_graph {R : B → B → Prop} {D : Set B}
    (hR : AllowedOverlap patterns R) (hD : IsAllowedDomain patterns D) :
    IsAllowedDomain patterns {x | ∃ y ∈ D, R x y} := by
  have hh := (hR.comp hD).allowed_domain_of_graph
  have he : {x | ∃ y z, R x z ∧ z ∈ D ∧ z = y} = {x | ∃ y ∈ D, R x y} := by
    ext x
    constructor
    · rintro ⟨y, z, hz, hd, rfl⟩
      exact ⟨z, hd, hz⟩
    · rintro ⟨y, hd, hy⟩
      exact ⟨y, y, hy, hd, rfl⟩
  rw [← he]
  exact hh

end AllowedOverlap

namespace ProjectedPicture

variable {A B C : Type}

/-- Start the partite construction with independent copies of all base charts. -/
def disjointBase [Finite B] [Finite C] (base : Set (B ↪ C)) : ProjectedPicture B C where
  Points := base × B
  Index := base
  chart i := ⟨fun b => (i, b), fun _ _ h => congrArg Prod.snd h⟩
  active := Set.univ
  project x := x.1.val x.2
  project_injective i := i.val.injective

@[simp] theorem disjointBase_projectedChart [Finite B] [Finite C] (base : Set (B ↪ C))
    (i : (disjointBase base).Index) : (disjointBase base).projectedChart i = i.val := by
  ext b
  rfl

theorem disjointBase_overBase [Finite B] [Finite C] (base : Set (B ↪ C)) :
    (disjointBase base).OverBase base := by
  intro i
  rw [disjointBase_projectedChart]
  exact i.property

theorem disjointBase_lifts [Finite B] [Finite C] (base : Set (B ↪ C)) :
    ∀ j ∈ base, ∃ i ∈ (disjointBase base).active, (disjointBase base).projectedChart i = j := by
  intro j hj
  exact ⟨⟨j, hj⟩, Set.mem_univ _, disjointBase_projectedChart base ⟨j, hj⟩⟩

theorem disjointBase_hasAllowedOverlaps [Finite B] [Finite C] (base : Set (B ↪ C))
    (patterns : Set (A ↪ B)) : (disjointBase base).HasAllowedOverlaps patterns := by
  intro i k
  by_cases hik : i = k
  · subst k
    convert (AllowedOverlap.identity : AllowedOverlap patterns (fun a b => a = b)) using 1
    funext a b
    exact propext ((disjointBase base).chart i).injective.eq_iff
  · convert (AllowedOverlap.empty : AllowedOverlap patterns (fun _ _ => False)) using 1
    funext a b
    apply propext
    exact iff_false_intro fun h => hik (congrArg Prod.fst h)

theorem disjointBase_conformal [Finite B] [Finite C] (base : Set (B ↪ C)) :
    (disjointBase base).Conformal := by
  intro S hS hclique
  obtain ⟨x, hx⟩ := hS
  have hxrange : x ∈ Set.range ((disjointBase base).chart x.1) := ⟨x.2, rfl⟩
  refine ⟨x.1, ?_⟩
  intro y hy
  by_cases hxy : x = y
  · exact hxy ▸ hxrange
  · obtain ⟨_, k, hxk, hyk⟩ := hclique hx hy hxy
    obtain ⟨b, hb⟩ := hxk
    exact (congrArg Prod.fst hb) ▸ hyk

theorem disjointBase_hasClosedSeparations [Finite B] [Finite C] (base : Set (B ↪ C))
    (patterns : Set (A ↪ B)) : (disjointBase base).HasClosedSeparations patterns := by
  intro x y hxy hnonadj
  have hpart : x.1 ≠ y.1 := by
    intro he
    exact hnonadj ⟨hxy, x.1, ⟨x.2, rfl⟩, ⟨y.2, Prod.ext he rfl⟩⟩
  let L : Set (disjointBase base).Points := {a | a.1 = x.1}
  refine ⟨L, Lᶜ, ⟨?_, ?_, Set.union_compl_self L, ?_⟩,
    ⟨rfl, fun hn => hn rfl⟩, ⟨fun h => hpart h.symm, fun h => hpart h.symm⟩⟩
  · intro i
    by_cases h : i = x.1
    · convert (AllowedOverlap.allowed_univ (marks := patterns)) using 1
      ext b
      exact iff_of_true h (Set.mem_univ _)
    · convert (AllowedOverlap.allowed_empty (marks := patterns)) using 1
      ext b
      exact iff_of_false h (Set.notMem_empty _)
  · intro i
    by_cases h : i = x.1
    · convert (AllowedOverlap.allowed_empty (marks := patterns)) using 1
      ext b
      exact iff_of_false (fun hn => hn h) (Set.notMem_empty _)
    · convert (AllowedOverlap.allowed_univ (marks := patterns)) using 1
      ext b
      exact iff_of_true h (Set.mem_univ _)
  · intro i
    by_cases h : i = x.1
    · left
      rintro _ ⟨b, rfl⟩
      exact h
    · right
      rintro _ ⟨b, rfl⟩
      exact h

/-- A closed union of charts can be isolated from the rest of the picture
through a closed trace on its own charts. -/
theorem Closed.isolate {P : ProjectedPicture B C} {patterns : Set (A ↪ B)}
    {M K : Set P.Points} (hM : P.Closed patterns M)
    (htrace : ∀ i, Set.range (P.chart i) ⊆ M →
      AllowedOverlap.IsAllowedDomain patterns (P.chart i ⁻¹' K))
    (houtside : ∀ i, ¬ Set.range (P.chart i) ⊆ M →
      Set.range (P.chart i) ⊆ (M \ K)ᶜ) :
    P.ClosedSeparation patterns M (M \ K)ᶜ := by
  classical
  refine ⟨hM, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : Set.range (P.chart i) ⊆ M
    · have he : P.chart i ⁻¹' (M \ K)ᶜ = P.chart i ⁻¹' K := by
        ext b
        have hb := hi ⟨b, rfl⟩
        simp [Set.mem_preimage, hb]
      rw [he]
      exact htrace i hi
    · have he : P.chart i ⁻¹' (M \ K)ᶜ = Set.univ := by
        ext b
        simp only [Set.mem_univ, iff_true]
        exact houtside i hi ⟨b, rfl⟩
      rw [he]
      exact AllowedOverlap.allowed_univ
  · ext x
    simp
    tauto
  · intro i
    by_cases hi : Set.range (P.chart i) ⊆ M
    · exact Or.inl hi
    · exact Or.inr (houtside i hi)

namespace FreeAttachment

variable (P : ProjectedPicture B C) (i : P.Index)
variable {patterns : Set (A ↪ B)} {R : B → B → Prop}
variable (hR : AllowedOverlap patterns R) (j : B ↪ C)
variable (hproject : ∀ ⦃x y⦄, R x y → P.project (P.chart i y) = j x)

/-- A glued chart introduces one new point for each coordinate outside the
domain of the attachment map. -/
abbrev Points (P : ProjectedPicture B C) (R : B → B → Prop) :=
  P.Points ⊕ {b : B // ¬∃ c, R b c}

noncomputable def gluedPoint (b : B) : Points P R := by
  classical
  exact if h : ∃ c, R b c then .inl (P.chart i (Classical.choose h)) else .inr ⟨b, h⟩

include hR in
theorem gluedPoint_of_related {x y : B} (h : R x y) :
    gluedPoint (R := R) P i x = .inl (P.chart i y) := by
  classical
  unfold gluedPoint
  let hex : ∃ z, R x z := ⟨y, h⟩
  rw [dite_eq_left hex, hR.unique_coordinates.1 (Classical.choose_spec hex) h]

theorem gluedPoint_of_fresh (b : {x : B // ¬∃ y, R x y}) :
    gluedPoint (R := R) P i b.val = .inr b := by
  classical
  unfold gluedPoint
  rw [dite_eq_right b.property]

include hR in
theorem gluedPoint_eq_old_iff {b : B} {x : P.Points} :
    gluedPoint (R := R) P i b = .inl x ↔ ∃ c, R b c ∧ P.chart i c = x := by
  classical
  constructor
  · intro hm
    by_cases h : ∃ c, R b c
    · obtain ⟨c, hc⟩ := h
      exact ⟨c, hc, Sum.inl.inj ((gluedPoint_of_related P i hR hc).symm.trans hm)⟩
    · rw [gluedPoint_of_fresh P i ⟨b, h⟩] at hm
      contradiction
  · rintro ⟨c, hc, rfl⟩
    exact gluedPoint_of_related P i hR hc

def newProject : Points P R → C
  | .inl x => P.project x
  | .inr b => j b.val

include hR hproject in
theorem newProject_gluedPoint (b : B) :
    newProject (R := R) P j (gluedPoint (R := R) P i b) = j b := by
  classical
  by_cases h : ∃ c, R b c
  · obtain ⟨c, hc⟩ := h
    rw [gluedPoint_of_related P i hR hc]
    exact hproject hc
  · rw [gluedPoint_of_fresh P i ⟨b, h⟩]
    rfl

/-- Adjoin a chart over `j`, identifying coordinates along `R` with a
single existing chart. All other coordinates are fresh. -/
noncomputable def picture [Finite B] : ProjectedPicture B C where
  Points := Points P R
  Index := P.Index ⊕ Unit
  chart
    | .inl k => ⟨fun b => .inl (P.chart k b),
        fun _ _ h => (P.chart k).injective (Sum.inl.inj h)⟩
    | .inr _ => ⟨gluedPoint (R := R) P i, fun x y h =>
        j.injective ((newProject_gluedPoint P i hR j hproject x).symm.trans
          ((congrArg (newProject (R := R) P j) h).trans
            (newProject_gluedPoint P i hR j hproject y)))⟩
  active := Sum.inl '' P.active
  project := newProject (R := R) P j
  project_injective
    | .inl k => P.project_injective k
    | .inr _ => by
        intro x y h
        apply j.injective
        change newProject P j (gluedPoint (R := R) P i x) =
          newProject P j (gluedPoint (R := R) P i y) at h
        simpa only [newProject_gluedPoint P i hR j hproject] using h

/-- The old picture embeds into an attachment, with its active charts. -/
noncomputable def embedding [Finite B] : Embedding P (picture P i hR j hproject) where
  point := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  index := Sum.inl
  map_chart _ _ := rfl
  map_active := by
    intro k hk
    exact ⟨k, hk, rfl⟩
  map_project _ := rfl

theorem overBase [Finite B] {base : Set (B ↪ C)} (hP : P.OverBase base) (hj : j ∈ base) :
    (picture P i hR j hproject).OverBase base := by
  rintro (k | ⟨⟩)
  · exact hP k
  · have he : (picture P i hR j hproject).projectedChart (.inr ()) = j := by
      ext b
      exact newProject_gluedPoint P i hR j hproject b
    rwa [he]

variable [Finite B]

theorem old_mem_oldChart {k : P.Index} {x : P.Points} :
    (Sum.inl x : Points P R) ∈ Set.range ((picture P i hR j hproject).chart (.inl k)) ↔
      x ∈ Set.range (P.chart k) := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, Sum.inl.inj hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩

theorem old_mem_newChart {x : P.Points} :
    (Sum.inl x : Points P R) ∈ Set.range ((picture P i hR j hproject).chart (.inr ())) ↔
      ∃ b c, R b c ∧ P.chart i c = x := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨c, hRbc, hc⟩ := (gluedPoint_eq_old_iff P i hR).mp hb
    exact ⟨b, c, hRbc, hc⟩
  · rintro ⟨b, c, hc, rfl⟩
    exact ⟨b, gluedPoint_of_related P i hR hc⟩

theorem fresh_mem_newChart (b : {x : B // ¬∃ y, R x y}) :
    (Sum.inr b : Points P R) ∈ Set.range ((picture P i hR j hproject).chart (.inr ())) :=
  ⟨b.val, gluedPoint_of_fresh P i b⟩

theorem fresh_not_mem_oldChart (b : {x : B // ¬∃ y, R x y}) (k : P.Index) :
    (Sum.inr b : Points P R) ∉ Set.range ((picture P i hR j hproject).chart (.inl k)) := by
  rintro ⟨c, hc⟩
  change Sum.inl (P.chart k c) = Sum.inr b at hc
  contradiction

theorem old_adjacency {x y : P.Points} :
    (chartGraph (picture P i hR j hproject).chart).Adj (.inl x) (.inl y) ↔
      (chartGraph P.chart).Adj x y := by
  constructor
  · rintro ⟨hne, k | ⟨⟩, hx, hy⟩
    · exact ⟨fun hh => hne (congrArg Sum.inl hh), k,
        (old_mem_oldChart P i hR j hproject).mp hx, (old_mem_oldChart P i hR j hproject).mp hy⟩
    · obtain ⟨_, b, _, hb⟩ := (old_mem_newChart P i hR j hproject).mp hx
      obtain ⟨_, c, _, hc⟩ := (old_mem_newChart P i hR j hproject).mp hy
      exact ⟨fun hh => hne (congrArg Sum.inl hh), i, ⟨b, hb⟩, ⟨c, hc⟩⟩
  · rintro ⟨hne, k, hx, hy⟩
    exact ⟨fun hh => hne (Sum.inl.inj hh), .inl k,
      (old_mem_oldChart P i hR j hproject).mpr hx, (old_mem_oldChart P i hR j hproject).mpr hy⟩

theorem neighbour_of_fresh {b : {x : B // ¬∃ y, R x y}} {x : Points P R}
    (h : (chartGraph (picture P i hR j hproject).chart).Adj (.inr b) x) :
    x ∈ Set.range ((picture P i hR j hproject).chart (.inr ())) := by
  rcases h with ⟨_, k | ⟨⟩, hb, hx⟩
  · exact (fresh_not_mem_oldChart P i hR j hproject b k hb).elim
  · exact hx

theorem hasAllowedOverlaps (hP : P.HasAllowedOverlaps patterns) :
    (picture P i hR j hproject).HasAllowedOverlaps patterns := by
  let Q := picture P i hR j hproject
  have mixed (k : P.Index) :
      AllowedOverlap patterns (fun a b => Q.chart (.inr ()) a = Q.chart (.inl k) b) := by
    have he : (fun a b => Q.chart (.inr ()) a = Q.chart (.inl k) b) =
        (fun a b => ∃ c, R a c ∧ P.chart i c = P.chart k b) := by
      funext a b
      exact propext (gluedPoint_eq_old_iff P i hR)
    rw [he]
    exact hR.comp (hP i k)
  intro k l
  rcases k with k | ⟨⟩ <;> rcases l with l | ⟨⟩
  · have he : (fun a b => Q.chart (.inl k) a = Q.chart (.inl l) b) =
        (fun a b => P.chart k a = P.chart l b) := by
      funext a b
      exact propext ⟨Sum.inl.inj, congrArg Sum.inl⟩
    change AllowedOverlap patterns (fun a b => Q.chart (.inl k) a = Q.chart (.inl l) b)
    rw [he]
    exact hP k l
  · convert (mixed k).symm using 1
    funext a b
    exact propext eq_comm
  · exact mixed l
  · have he : (fun a b => Q.chart (.inr ()) a = Q.chart (.inr ()) b) =
        (fun a b => a = b) := by
      funext a b
      exact propext (Q.chart (.inr ())).injective.eq_iff
    change AllowedOverlap patterns (fun a b => Q.chart (.inr ()) a = Q.chart (.inr ()) b)
    rw [he]
    exact AllowedOverlap.identity

theorem conformal (hP : P.Conformal) : (picture P i hR j hproject).Conformal := by
  intro S hS hclique
  by_cases hfresh : ∃ b : {x : B // ¬∃ y, R x y}, Sum.inr b ∈ S
  · obtain ⟨b, hb⟩ := hfresh
    refine ⟨.inr (), fun x hx => ?_⟩
    by_cases h : Sum.inr b = x
    · exact h ▸ fresh_mem_newChart P i hR j hproject b
    · exact neighbour_of_fresh P i hR j hproject (hclique hb hx h)
  · let T : Set P.Points := Sum.inl ⁻¹' S
    have hT : T.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      cases x with
      | inl a => exact ⟨a, hx⟩
      | inr b => exact (hfresh ⟨b, hx⟩).elim
    have hc : (chartGraph P.chart).IsClique T := by
      intro x hx y hy hxy
      exact (old_adjacency P i hR j hproject).mp (hclique hx hy (fun he => hxy (Sum.inl.inj he)))
    obtain ⟨k, hk⟩ := hP T hT hc
    refine ⟨.inl k, ?_⟩
    rintro (x | b) hx
    · exact (old_mem_oldChart P i hR j hproject).mpr (hk hx)
    · exact (hfresh ⟨b, hx⟩).elim

/-- A closed set of old points stays closed in the enlarged picture. -/
theorem closed_oldSide {S : Set P.Points} (hS : P.Closed patterns S) :
    (picture P i hR j hproject).Closed patterns (Sum.inl '' S) := by
  rintro (k | ⟨⟩)
  · have he : (picture P i hR j hproject).chart (.inl k) ⁻¹' (Sum.inl '' S) =
        P.chart k ⁻¹' S := by
      ext b
      constructor
      · rintro ⟨a, ha, he⟩
        change P.chart k b ∈ S
        exact (Sum.inl.inj he) ▸ ha
      · intro hb
        exact ⟨P.chart k b, hb, rfl⟩
    rw [he]
    exact hS k
  · have he : (picture P i hR j hproject).chart (.inr ()) ⁻¹' (Sum.inl '' S) =
        {b | ∃ c ∈ P.chart i ⁻¹' S, R b c} := by
      ext b
      constructor
      · rintro ⟨a, ha, he⟩
        obtain ⟨c, hbc, hc⟩ := (gluedPoint_eq_old_iff P i hR).mp he.symm
        exact ⟨c, show P.chart i c ∈ S from hc.symm ▸ ha, hbc⟩
      · rintro ⟨c, hc, hbc⟩
        exact ⟨P.chart i c, hc, (gluedPoint_of_related P i hR hbc).symm⟩
    rw [he]
    exact hR.allowed_preimage_of_graph (hS i)

private def withFresh (S : Set P.Points) : Set (Points P R) :=
  Sum.inl '' S ∪ Set.range Sum.inr

private theorem newChart_sub_withFresh {S : Set P.Points} (hi : Set.range (P.chart i) ⊆ S) :
    Set.range ((picture P i hR j hproject).chart (.inr ())) ⊆ withFresh (R := R) P S := by
  classical
  rintro z ⟨b, rfl⟩
  by_cases hb : ∃ c, R b c
  · obtain ⟨c, hc⟩ := hb
    change gluedPoint P i b ∈ _
    rw [gluedPoint_of_related P i hR hc]
    exact Or.inl ⟨P.chart i c, hi ⟨c, rfl⟩, rfl⟩
  · change gluedPoint P i b ∈ _
    rw [gluedPoint_of_fresh P i ⟨b, hb⟩]
    exact Or.inr ⟨⟨b, hb⟩, rfl⟩

private theorem closed_withFresh {S : Set P.Points} (hS : P.Closed patterns S)
    (hi : Set.range (P.chart i) ⊆ S) :
    (picture P i hR j hproject).Closed patterns (withFresh (R := R) P S) := by
  rintro (k | ⟨⟩)
  · have he : (picture P i hR j hproject).chart (.inl k) ⁻¹' withFresh (R := R) P S =
        P.chart k ⁻¹' S := by
      ext b
      constructor
      · rintro (⟨x, hx, he⟩ | ⟨x, he⟩)
        · change P.chart k b ∈ S
          exact (Sum.inl.inj he) ▸ hx
        · change Sum.inr x = Sum.inl (P.chart k b) at he
          contradiction
      · intro hb
        exact Or.inl ⟨P.chart k b, hb, rfl⟩
    rw [he]
    exact hS k
  · have he : (picture P i hR j hproject).chart (.inr ()) ⁻¹' withFresh (R := R) P S =
        Set.univ := by
      ext b
      exact iff_true_intro (newChart_sub_withFresh P i hR j hproject hi ⟨b, rfl⟩)
    rw [he]
    exact AllowedOverlap.allowed_univ

private theorem extend_separation {L S : Set P.Points}
    (h : P.ClosedSeparation patterns L S) (hi : Set.range (P.chart i) ⊆ L) :
    (picture P i hR j hproject).ClosedSeparation patterns (withFresh (R := R) P L) (Sum.inl '' S) := by
  refine ⟨closed_withFresh P i hR j hproject h.closed_left hi,
    closed_oldSide P i hR j hproject h.closed_right, ?_, ?_⟩
  · ext a
    refine iff_true_intro ?_
    cases a with
    | inl x =>
        have hx : x ∈ L ∪ S := by rw [h.covers]; exact Set.mem_univ _
        rcases hx with hx | hx
        · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inr ⟨x, hx, rfl⟩
    | inr b => exact Or.inl (Or.inr ⟨b, rfl⟩)
  · rintro (k | ⟨⟩)
    · rcases h.charts k with hk | hk
      · left
        rintro _ ⟨b, rfl⟩
        exact Or.inl ⟨P.chart k b, hk ⟨b, rfl⟩, rfl⟩
      · right
        rintro _ ⟨b, rfl⟩
        exact ⟨P.chart k b, hk ⟨b, rfl⟩, rfl⟩
    · exact Or.inl (newChart_sub_withFresh P i hR j hproject hi)

private theorem separate_old_points {x y : P.Points} {L S : Set P.Points}
    (h : P.ClosedSeparation patterns L S) (hi : Set.range (P.chart i) ⊆ L)
    (hx : x ∈ L \ S) (hy : y ∈ S \ L) :
    ∃ L' S', (picture P i hR j hproject).ClosedSeparation patterns L' S' ∧
      Sum.inl x ∈ L' \ S' ∧ Sum.inl y ∈ S' \ L' := by
  refine ⟨withFresh (R := R) P L, Sum.inl '' S, extend_separation P i hR j hproject h hi,
    ⟨Or.inl ⟨x, hx.1, rfl⟩, ?_⟩, ⟨⟨y, hy.1, rfl⟩, ?_⟩⟩
  · rintro ⟨a, ha, he⟩
    exact hx.2 ((Sum.inl.inj he) ▸ ha)
  · rintro (⟨a, ha, he⟩ | ⟨b, he⟩)
    · exact hy.2 ((Sum.inl.inj he) ▸ ha)
    · contradiction

omit [Finite B] in
private theorem closed_chart_range {Q : ProjectedPicture B C}
    (hQ : Q.HasAllowedOverlaps patterns) (k : Q.Index) :
    Q.Closed patterns (Set.range (Q.chart k)) := by
  intro l
  convert (hQ l k).allowed_domain_of_graph using 1
  ext x
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y, h.symm⟩
  · rintro ⟨y, h⟩
    exact ⟨y, h.symm⟩

private theorem separate_fresh_point (hP : P.HasAllowedOverlaps patterns)
    (b : {x : B // ¬∃ y, R x y}) (x : P.Points)
    (h : ¬ (chartGraph (picture P i hR j hproject).chart).Adj (.inr b) (.inl x)) :
    ∃ L S, (picture P i hR j hproject).ClosedSeparation patterns L S ∧
      Sum.inr b ∈ L \ S ∧ Sum.inl x ∈ S \ L := by
  let Q := picture P i hR j hproject
  let L : Set Q.Points := Set.range (Q.chart (.inr ()))
  let S : Set Q.Points := Sum.inl '' (Set.univ : Set P.Points)
  have hc : Q.Closed patterns S :=
    closed_oldSide P i hR j hproject (fun k => by simpa using AllowedOverlap.allowed_univ (marks := patterns))
  have hb : (Sum.inr b : Q.Points) ∈ L := fresh_mem_newChart P i hR j hproject b
  refine ⟨L, S, ⟨closed_chart_range (hasAllowedOverlaps P i hR j hproject hP) _, hc, ?_, ?_⟩,
    ⟨hb, ?_⟩, ⟨⟨x, Set.mem_univ _, rfl⟩, ?_⟩⟩
  · ext a
    refine iff_true_intro ?_
    rcases a with y | c
    · exact Or.inr ⟨y, Set.mem_univ _, rfl⟩
    · exact Or.inl (fresh_mem_newChart P i hR j hproject c)
  · rintro (k | ⟨⟩)
    · right
      rintro _ ⟨a, rfl⟩
      exact ⟨P.chart k a, Set.mem_univ _, rfl⟩
    · exact Or.inl (fun _ ha => ha)
  · rintro ⟨y, _, he⟩
    contradiction
  · intro hx
    exact h ⟨by intro he; contradiction, .inr (), hb, hx⟩

theorem hasClosedSeparations (hP : P.HasAllowedOverlaps patterns)
    (hsep : P.HasClosedSeparations patterns) :
    (picture P i hR j hproject).HasClosedSeparations patterns := by
  intro x y hne hnonadj
  rcases x with (x | a) <;> rcases y with (y | b)
  · obtain ⟨L, S, h, hx, hy⟩ :=
      hsep (fun he => hne (congrArg Sum.inl he))
        (fun ha => hnonadj ((old_adjacency P i hR j hproject).mpr ha))
    rcases h.charts i with hi | hi
    · exact separate_old_points P i hR j hproject h hi hx hy
    · obtain ⟨S', L', hh, hy', hx'⟩ := separate_old_points P i hR j hproject h.symm hi hy hx
      exact ⟨L', S', hh.symm, hx', hy'⟩
  · obtain ⟨S, L, hh, hy, hx⟩ :=
      separate_fresh_point P i hR j hproject hP b x (fun ha => hnonadj ha.symm)
    exact ⟨L, S, hh.symm, hx, hy⟩
  · exact separate_fresh_point P i hR j hproject hP a y hnonadj
  · exact (hnonadj ⟨hne, .inr (), fresh_mem_newChart P i hR j hproject a,
      fresh_mem_newChart P i hR j hproject b⟩).elim

end FreeAttachment

end ProjectedPicture

end RamseyGroups
