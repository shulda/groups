module

public import Groups.Acyclic.DirectProduct
public import Groups.CosetNormalization
public import Groups.CosetRefinement
public import Groups.PictureGeometry
public import Groups.TracePartition

@[expose] public section

namespace RamseyGroups.ProjectedPicture

open AllowedOverlap

variable {A B C : Type}

/-- Normalization at a footprint means agreement on every common trace with
that footprint. -/
def NormalizedAt (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) (s : Set C) : Prop :=
  ∀ ⦃i j T⦄, T ⊆ Set.range (P.chart i) → T ⊆ Set.range (P.chart j) → P.project '' T = s →
    AgreesOn (P.chart i) (P.chart j) patterns T

/-- Types of actual marked carriers of a picture. -/
abbrev MarkType (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) :=
  {M : Set P.Points // ∃ j, M ∈ P.marks patterns j}

variable [Finite B]

private theorem normalization_step (P : ProjectedPicture B C) {base : Set (B ↪ C)}
    {patterns : Set (A ↪ B)} (hbase : P.OverBase base) (hcomp : CompatibleBaseMarks base patterns)
    {r : Nat} (hr : 0 < r) (hramsey : P.HasRamseyActiveCharts patterns (Fin r))
    (s : Set C) :
    ∃ Q : ProjectedPicture B C, Q.OverBase base ∧ Q.HasRamseyActiveCharts patterns (Fin r) ∧
      Q.NormalizedAt patterns s ∧
      ∀ t, P.NormalizedAt patterns t → Q.NormalizedAt patterns t := by
  classical
  let I := MarkType P patterns
  let C₀ := Option (Set P.Index)
  let : Fintype P.Index := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let : Fintype C₀ := Fintype.ofFinite _
  let carriers (i : I) := i.val
  let privates : Set I := {i | s ⊆ P.project '' carriers i}
  let threshold := Fintype.card C₀ * Fintype.card I * r + 1
  obtain ⟨G, groupG, finiteG, groupOn, hinter, _, hfull, hprivate, _, hlarge⟩ :=
    exists_private_mark_groups privates threshold
  let _ : Group G := groupG
  let _ : Finite G := finiteG
  let _ : Fintype G := Fintype.ofFinite _
  let marksAt (j : P.Index) : Set I := {i | carriers i ∈ P.marks patterns j}
  let classOf := P.traceClass patterns s
  have indexedRamsey (colour : I → Fin r) :
      ∃ j, MarksMonochromatic marksAt colour j := by
    let extended (M : Set P.Points) : Fin r :=
      if h : ∃ j, M ∈ P.marks patterns j then colour ⟨M, h⟩ else ⟨0, hr⟩
    obtain ⟨j, _, hmono⟩ := hramsey extended
    refine ⟨j, fun i i' hi hi' => ?_⟩
    have eq (t : I) : extended (carriers t) = colour t := by
      unfold extended
      rw [dite_eq_left t.property]
    rw [← eq i, ← eq i']
    exact hmono hi hi'
  have two_pow (n : Nat) : n ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
        rw [pow_succ]
        have h := Nat.one_le_two_pow (n := n)
        omega
  obtain ⟨assign, hselect⟩ := exists_coset_partition_selection hr (two_pow r)
    (Nat.succ_pos _) (Nat.lt_succ_self _) carriers marksAt classOf privates groupOn
    (groupOn_mono hinter) hlarge (by
      intro i j m hm hi hj
      exact traceClass_eq_of_shared_mark hbase hcomp hi hj hm) indexedRamsey
  let keep : Set (P.Index × G) := {jg | classOf jg.1 = assign jg.2}
  let Q := P.cosetRefinement carriers groupOn keep
  have hQramsey : Q.HasRamseyActiveCharts patterns (Fin r) := by
    intro colour
    obtain ⟨g, j, hj, hmono⟩ := hselect colour
    refine ⟨⟨(j, g), hj⟩, Set.mem_univ _, ?_⟩
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    let i : I := ⟨Set.range (P.chart j ∘ p), j, p, hp, rfl⟩
    let i' : I := ⟨Set.range (P.chart j ∘ q), j, q, hq, rfl⟩
    have H := hmono (i := i) (i' := i') ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    change colour (Set.range (CosetPoint.chartAt (P.chart j) g ∘ p)) =
      colour (Set.range (CosetPoint.chartAt (P.chart j) g ∘ q))
    exact (congrArg colour (range_chartAt_comp_of_mark carriers groupOn (i := i) rfl g)).trans
      (H.trans (congrArg colour (range_chartAt_comp_of_mark carriers groupOn (i := i') rfl g)).symm)
  refine ⟨Q, cosetRefinement_overBase hbase carriers groupOn keep, hQramsey, ?_, ?_⟩
  · intro j k T hTj hTk hT
    let S := CosetPoint.vertex '' T
    have hproj : P.project '' S = s := by
      change P.project '' (CosetPoint.vertex '' T) = _
      exact (Set.image_image (f := CosetPoint.vertex) (g := P.project) (s := T)).trans hT
    have hg : j.val.2 = k.val.2 := positions_eq_of_private_trace carriers groupOn
      hinter hfull hprivate hTj hTk (fun i hi => by
        change s ⊆ P.project '' carriers i
        rw [← hproj]
        exact Set.image_mono hi)
    have hclass : classOf j.val.1 = classOf k.val.1 :=
      j.property.trans ((congrArg assign hg).trans k.property.symm)
    have hSj : S ⊆ Set.range (P.chart j.val.1) := by
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨b, hb⟩ := hTj hz
      exact ⟨b, congrArg CosetPoint.vertex hb⟩
    have hSk : S ⊆ Set.range (P.chart k.val.1) := by
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨b, hb⟩ := hTk hz
      exact ⟨b, congrArg CosetPoint.vertex hb⟩
    have hjTrace := P.trace_eq_of_project_image hSj hproj
    have hkTrace := P.trace_eq_of_project_image hSk hproj
    have hjProj : P.project '' P.trace s j.val.1 = s := hjTrace.symm ▸ hproj
    have hkProj : P.project '' P.trace s k.val.1 = s := hkTrace.symm ▸ hproj
    have htrace := agreeing_of_traceClass_eq hjProj hkProj hclass
    have hold : AgreesOn (P.chart j.val.1) (P.chart k.val.1) patterns S := hjTrace ▸ htrace.2
    have hlift := agreesOn_coset_same_position carriers groupOn hTj hold
    change AgreesOn
      (CosetPoint.chartAt (P.chart j.val.1) j.val.2)
      (CosetPoint.chartAt (P.chart k.val.1) k.val.2) patterns T
    rw [← hg]
    exact hlift
  · intro t hnorm j k T hTj hTk hT
    let S := CosetPoint.vertex '' T
    have hproj : P.project '' S = t := by
      change P.project '' (CosetPoint.vertex '' T) = _
      exact (Set.image_image (f := CosetPoint.vertex) (g := P.project) (s := T)).trans hT
    have hSj : S ⊆ Set.range (P.chart j.val.1) := by
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨b, hb⟩ := hTj hz
      exact ⟨b, congrArg CosetPoint.vertex hb⟩
    have hSk : S ⊆ Set.range (P.chart k.val.1) := by
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨b, hb⟩ := hTk hz
      exact ⟨b, congrArg CosetPoint.vertex hb⟩
    apply agreesOn_coset_lift carriers groupOn hinter hfull hTj hTk (hnorm hSj hSk hproj)
    intro i hi
    obtain ⟨l, p, hp, he⟩ := i.property
    have hi' : S ⊆ Set.range (fun a => P.chart l (p a)) := he.symm ▸ hi
    have hSl : S ⊆ Set.range (P.chart l) := hi'.trans (Set.range_comp_subset_range _ _)
    change _ ⊆ i.val
    rw [← he]
    exact closed_trace_in_mark hp hi' hSj (hnorm hSj hSl hproj)

/-- After iterating normalization over all base footprints, the picture has
allowed overlaps and still has the same Ramsey property. -/
theorem exists_normalized [Finite C] (P : ProjectedPicture B C) {base : Set (B ↪ C)}
    {patterns : Set (A ↪ B)} (hbase : P.OverBase base) (hcomp : CompatibleBaseMarks base patterns)
    {r : Nat} (hr : 0 < r) (hramsey : P.HasRamseyActiveCharts patterns (Fin r)) :
    ∃ Q : ProjectedPicture B C, Q.OverBase base ∧ Q.HasRamseyActiveCharts patterns (Fin r) ∧
      Q.HasAllowedOverlaps patterns := by
  classical
  let : Fintype C := Fintype.ofFinite _
  have sweep (F : Finset (Set C)) :
      ∃ Q : ProjectedPicture B C, Q.OverBase base ∧ Q.HasRamseyActiveCharts patterns (Fin r) ∧
        ∀ s ∈ F, Q.NormalizedAt patterns s := by
    induction F using Finset.induction_on with
    | empty => exact ⟨P, hbase, hramsey, by simp⟩
    | @insert s F hs ih =>
        obtain ⟨Q, hQ, hQr, hnorm⟩ := ih
        obtain ⟨R, hR, hRr, hnew, hpersist⟩ := normalization_step Q hQ hcomp hr hQr s
        refine ⟨R, hR, hRr, fun t ht => ?_⟩
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact hnew
        · exact hpersist t (hnorm t ht)
  obtain ⟨Q, hQ, hQr, hnorm⟩ := sweep Finset.univ
  refine ⟨Q, hQ, hQr, fun j k => ?_⟩
  let T := Set.range (Q.chart j) ∩ Set.range (Q.chart k)
  have h := hnorm (Q.project '' T) (Finset.mem_univ _) (i := j) (j := k)
    (T := T) Set.inter_subset_left Set.inter_subset_right rfl
  exact h.full_overlap

end RamseyGroups.ProjectedPicture
