module

public import Groups.CosetChartGraph
public import Groups.CosetConformality
public import Groups.CosetPruning
public import Groups.PictureNormalization

public section

namespace RamseyGroups

/-- Finite coset groups with the intersection and short contraction properties
required to eliminate induced squares and pentagons. -/
@[expose] def HasCutoffFiveCosetGroups : Prop :=
  ∀ (I : Type) [Finite I] (privates : Set I) (L : Nat),
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (K : Set I → Subgroup G),
      (∀ D E, K D ⊓ K E = K (D ∩ E)) ∧ K ∅ = ⊥ ∧ K Set.univ = ⊤ ∧ K privates = ⊥ ∧
      (∀ i ∉ privates, L ≤ Nat.card (K {i})) ∧ HasCosetContractions (subgroupCosets K) 5

namespace ProjectedPicture

variable {A B C I G : Type}

/-- An induced cycle of length four or five, given by its cyclic enumeration. -/
@[expose] def IsShortCycle (P : ProjectedPicture B C) {n : Nat} [NeZero n] (c : Fin n ↪ P.Points) : Prop :=
  (n = 4 ∨ n = 5) ∧ ∀ i j, (chartGraph P.chart).Adj (c i) (c j) ↔ CyclicAdjacent i j

/-- Retain all lifted charts for the ambient graph. The selected family is
recorded in the active set only. -/
@[expose] def fullCosetPicture [Group G] [Finite G] (P : ProjectedPicture B C)
    (carriers : I → Set P.Points) (groupOn : Set I → Subgroup G)
    (active : Set (P.Index × G)) : ProjectedPicture B C where
  Points := CosetPoint (fun x => groupOn {i | x ∈ carriers i})
  Index := P.Index × G
  finitePoints := Finite.of_injective
    (fun z => (z.vertex, z.positions)) (fun _ _ h => CosetPoint.ext
      (congrArg Prod.fst h) (congrArg Prod.snd h))
  finiteIndex := inferInstance
  chart i := CosetPoint.chartAt (P.chart i.1) i.2
  active := active
  project x := P.project x.vertex
  project_injective i := P.project_injective i.1

/-- Chart and short-cycle projections used in the pruning iteration. -/
structure CycleProjection (P Q : ProjectedPicture B C) where
  point : Q.Points → P.Points
  index : Q.Index → P.Index
  map_chart : ∀ i b, point (Q.chart i b) = P.chart (index i) b
  map_project : ∀ x, P.project (point x) = Q.project x
  map_short_cycle : ∀ {n : Nat} [NeZero n] (c : Fin n ↪ Q.Points), Q.IsShortCycle c →
    ∃ d : Fin n ↪ P.Points, P.IsShortCycle d ∧ ∀ i, d i = point (c i)

def CycleProjection.refl (P : ProjectedPicture B C) : CycleProjection P P where
  point := id
  index := id
  map_chart _ _ := rfl
  map_project _ := rfl
  map_short_cycle c hc := ⟨c, hc, fun _ => rfl⟩

@[expose] def CycleProjection.trans {P Q R : ProjectedPicture B C}
    (f : CycleProjection P Q) (g : CycleProjection Q R) : CycleProjection P R where
  point := f.point ∘ g.point
  index := f.index ∘ g.index
  map_chart i b := by simp only [Function.comp_apply, g.map_chart, f.map_chart]
  map_project x := by simp only [Function.comp_apply, f.map_project, g.map_project]
  map_short_cycle c hc := by
    obtain ⟨d, hd, he⟩ := g.map_short_cycle c hc
    obtain ⟨e, hE, hcomp⟩ := f.map_short_cycle d hd
    exact ⟨e, hE, fun i => (hcomp i).trans (congrArg f.point (he i))⟩

theorem CycleProjection.pull_closed {P Q : ProjectedPicture B C} (p : CycleProjection P Q)
    {patterns : Set (A ↪ B)} {S : Set P.Points} (hS : P.Closed patterns S) :
    Q.Closed patterns (p.point ⁻¹' S) := by
  intro i
  have he : Q.chart i ⁻¹' (p.point ⁻¹' S) = P.chart (p.index i) ⁻¹' S := by
    ext x
    change p.point (Q.chart i x) ∈ S ↔ P.chart (p.index i) x ∈ S
    rw [p.map_chart]
  rw [he]
  exact hS _

theorem CycleProjection.pull_separation {P Q : ProjectedPicture B C} (p : CycleProjection P Q)
    {patterns : Set (A ↪ B)} {L R : Set P.Points} (h : P.ClosedSeparation patterns L R) :
    Q.ClosedSeparation patterns (p.point ⁻¹' L) (p.point ⁻¹' R) := by
  refine ⟨p.pull_closed h.closed_left, p.pull_closed h.closed_right, ?_, ?_⟩
  · rw [← Set.preimage_union, h.covers, Set.preimage_univ]
  · intro j
    rcases h.charts (p.index j) with hl | hr
    · left
      rintro x ⟨b, rfl⟩
      change p.point (Q.chart j b) ∈ L
      rw [p.map_chart]
      exact hl ⟨b, rfl⟩
    · right
      rintro x ⟨b, rfl⟩
      change p.point (Q.chart j b) ∈ R
      rw [p.map_chart]
      exact hr ⟨b, rfl⟩

theorem CycleProjection.overBase {P Q : ProjectedPicture B C} (p : CycleProjection P Q)
    {base : Set (B ↪ C)} (h : P.OverBase base) : Q.OverBase base := by
  intro i
  have he : Q.projectedChart i = P.projectedChart (p.index i) := by
    ext b
    change Q.project (Q.chart i b) = P.project (P.chart (p.index i) b)
    rw [← p.map_chart, p.map_project]
  rw [he]
  exact h _

/-- The selected active charts are all entirely kept. -/
@[expose] def ActiveChartsIn (P : ProjectedPicture B C) (S : Set P.Points) : Prop :=
  ∀ i ∈ P.active, Set.range (P.chart i) ⊆ S

private theorem index_colour_selection {P : ProjectedPicture B C}
    {patterns : Set (A ↪ B)} {r : Nat} (hr : 0 < r)
    (hramsey : P.HasRamseyActiveCharts patterns (Fin r))
    (colour : MarkType P patterns → Fin r) :
    ∃ j : P.active, MarksMonochromatic
      (fun j (i : MarkType P patterns) => i.val ∈ P.marks patterns j.val) colour j := by
  classical
  let extended (M : Set P.Points) : Fin r :=
    if h : ∃ j, M ∈ P.marks patterns j then colour ⟨M, h⟩ else ⟨0, hr⟩
  obtain ⟨j, hj, hmono⟩ := hramsey extended
  exact ⟨⟨j, hj⟩, fun i i' hi hi' => (by
    simpa only [extended, dite_eq_left i.property, dite_eq_left i'.property] using hmono hi hi')⟩

private theorem two_pow_bounds (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ]
      have h := Nat.one_le_two_pow (n := n)
      omega

/-- One step of removing short cycles across a closed separation. -/
theorem prune_separation (groups : HasCutoffFiveCosetGroups) (P : ProjectedPicture B C)
    {patterns : Set (A ↪ B)} {r : Nat} (hr : 0 < r)
    (hramsey : P.HasRamseyActiveCharts patterns (Fin r))
    (hoverlap : P.HasAllowedOverlaps patterns) (hconformal : P.Conformal)
    {L R Q₀ : Set P.Points} (hsep : P.ClosedSeparation patterns L R)
    (hclosed : P.Closed patterns Q₀) (hactive : P.ActiveChartsIn Q₀) :
    ∃ (Q : ProjectedPicture B C) (π : CycleProjection P Q) (kept : Set Q.Points),
      Q.HasRamseyActiveCharts patterns (Fin r) ∧ Q.HasAllowedOverlaps patterns ∧ Q.Conformal ∧
      Q.Closed patterns kept ∧ Q.ActiveChartsIn kept ∧ kept ⊆ π.point ⁻¹' Q₀ ∧
      ∀ {n : Nat} [NeZero n] (c : Fin n ↪ Q.Points), Q.IsShortCycle c →
        (∀ i, c i ∈ kept) → ∀ i j, π.point (c i) ∈ L \ R → π.point (c j) ∈ R \ L → False := by
  classical
  let I := MarkType P patterns
  let : Fintype I := Fintype.ofFinite I
  let carriers (i : I) := i.val
  let privates : Set I := {i | ¬ carriers i ⊆ L ∩ R}
  let threshold := Fintype.card Bool * Fintype.card I * r + 1
  obtain ⟨G, groupG, finiteG, groupOn, hinter, hempty, hfull, hprivate, hlarge, hcontr⟩ :=
    groups I privates threshold
  let _ : Group G := groupG
  let _ : Finite G := finiteG
  let _ : Fintype G := Fintype.ofFinite G
  let cls (j : P.Index) : Bool := decide (Set.range (P.chart j) ⊆ L)
  have cls_side {i : P.Index} : Set.range (P.chart i) ⊆
      (if cls i then L else R) := by
    by_cases h : Set.range (P.chart i) ⊆ L
    · simp [cls, h]
    · simpa [cls, h] using (hsep.charts i).resolve_left h
  have source_mark {i : P.Index} {M : Set P.Points} (h : M ∈ P.marks patterns i) :
      M ⊆ Set.range (P.chart i) := by
    obtain ⟨p, hp, rfl⟩ := h
    exact Set.range_comp_subset_range _ _
  let marksAt (j : P.active) : Set I := {i | carriers i ∈ P.marks patterns j.val}
  have private_class {i j : P.active} {M : I}
      (hm : M ∈ privates) (hi : M ∈ marksAt i) (hj : M ∈ marksAt j) : cls i.val = cls j.val := by
    by_contra hn
    have hl := (source_mark hi).trans (cls_side (i := i.val))
    have hr := (source_mark hj).trans (cls_side (i := j.val))
    cases hci : cls i.val <;> cases hcj : cls j.val
    · exact hn (hci.trans hcj.symm)
    · apply hm
      exact fun x hx => ⟨by simpa only [hcj, ite_true] using hr hx,
        by simpa only [hci, Bool.false_eq_true, ite_false] using hl hx⟩
    · apply hm
      exact fun x hx => ⟨by simpa only [hci, ite_true] using hl hx,
        by simpa only [hcj, Bool.false_eq_true, ite_false] using hr hx⟩
    · exact hn (hci.trans hcj.symm)
  obtain ⟨assign, hselect⟩ := exists_coset_partition_selection hr (two_pow_bounds r)
    (Nat.succ_pos _) (Nat.lt_succ_self _) carriers marksAt (fun j => cls j.val)
    privates groupOn (groupOn_mono hinter) hlarge (by intro i j m; exact private_class)
    (index_colour_selection hr hramsey)
  let active : Set (P.Index × G) := {jg | jg.1 ∈ P.active ∧ cls jg.1 = assign jg.2}
  let Q := P.fullCosetPicture carriers groupOn active
  let H (x : P.Points) := groupOn {i | x ∈ carriers i}
  have hgraph : chartGraph Q.chart = CosetPoint.graph (H := H) (chartGraph P.chart) :=
    CosetPoint.chartGraph_chartAt_eq P.chart
  have htriv {x : P.Points} (hx : x ∉ L ∩ R) : H x = ⊥ := by
    have hsub : {i | x ∈ carriers i} ⊆ privates := fun i hi hs => hx (hs hi)
    have hle : H x ≤ groupOn privates := groupOn_mono hinter hsub
    rw [hprivate] at hle
    exact le_antisymm hle bot_le
  have hsupported ⦃x y : P.Points⦄ ⦃i : I⦄ (hne : x ≠ y)
      (hx : x ∈ carriers i) (hy : y ∈ carriers i) : (chartGraph P.chart).Adj x y := by
    obtain ⟨j, hj⟩ := i.property
    exact ⟨hne, j, source_mark hj hx, source_mark hj hy⟩
  have hthin ⦃x y : P.Points⦄ (hne : x ≠ y) (hna : ¬ (chartGraph P.chart).Adj x y) :
      H x ⊓ H y = ⊥ := by
    exact CosetPoint.thin_of_support (chartGraph P.chart) (fun x => {i | x ∈ carriers i})
      groupOn hinter hempty (by intro x y i hne hx hy; exact hsupported hne hx hy) hne hna
  have hfamily (z : Q.Points) : z.positions ∈ subgroupCosets groupOn := by
    obtain ⟨g, hg⟩ := z.isCoset
    exact ⟨{i | z.vertex ∈ carriers i}, g, hg⟩
  have loc {n : Nat} [NeZero n] (c : Fin n ↪ Q.Points) (hc : Q.IsShortCycle c) :
      ∃ g, (∀ i, g ∈ (c i).positions) ∧ Function.Injective (CosetPoint.vertex ∘ c) ∧
        ∀ i j, (chartGraph P.chart).Adj (c i).vertex (c j).vertex ↔ CyclicAdjacent i j := by
    have hnd : n ≤ 5 := by rcases hc.1 with h | h <;> omega
    apply localize_short_coset_cycle (CosetPoint.graphProjection _ (by
      intro x y hne hna
      exact hthin hne hna)) hcontr hfamily hc.1 hnd c
    exact hgraph ▸ hc.2
  let proj : CycleProjection P Q :=
    { point := CosetPoint.vertex
      index := Prod.fst
      map_chart := fun _ _ => rfl
      map_project := fun _ => rfl
      map_short_cycle := fun c hc => by
        obtain ⟨_, _, hinj, hC⟩ := loc c hc
        exact ⟨⟨CosetPoint.vertex ∘ c, hinj⟩, ⟨hc.1, hC⟩, fun _ => rfl⟩ }
  let cut := CosetPoint.prune (H := H) L R assign
  let kept := cut ∩ proj.point ⁻¹' Q₀
  refine ⟨Q, proj, kept, ?_, ?_, ?_, ?_, ?_, Set.inter_subset_right, ?_⟩
  · intro colour
    obtain ⟨g, j, hj, hm⟩ := hselect colour
    refine ⟨(j.val, g), ⟨j.property, hj⟩, ?_⟩
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    let i : I := ⟨Set.range (P.chart j.val ∘ p), j.val, p, hp, rfl⟩
    let i' : I := ⟨Set.range (P.chart j.val ∘ q), j.val, q, hq, rfl⟩
    have hsame := hm (i := i) (i' := i') ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact (congrArg colour (range_chartAt_comp_of_mark carriers groupOn (i := i) rfl g)).trans
      (hsame.trans (congrArg colour (range_chartAt_comp_of_mark carriers groupOn (i := i') rfl g)).symm)
  · intro i j
    apply full_coset_overlap_allowed P.chart carriers _ hoverlap groupOn hinter hfull
    intro i
    obtain ⟨j, p, hp, he⟩ := i.property
    exact ⟨j, p, hp, he.symm⟩
  · intro S hSne hClique
    let Sfin := (Set.toFinite S).toFinset
    have hSfin : (Sfin : Set Q.Points) = S := (Set.toFinite S).coe_toFinset
    have hnonempty : Sfin.Nonempty := by
      obtain ⟨x, hx⟩ := hSne
      refine ⟨x, ?_⟩
      change x ∈ (Sfin : Set Q.Points)
      rwa [hSfin]
    have hclique : (CosetPoint.graph (chartGraph P.chart)).IsClique (Sfin : Set Q.Points) := by
      rw [← hgraph, hSfin]
      exact hClique
    have oldConformal (T : Finset P.Points) (hT : T.Nonempty)
        (hclique : (chartGraph P.chart).IsClique (T : Set P.Points)) :
        ∃ j, (T : Set P.Points) ⊆ Set.range (P.chart j) := by
      obtain ⟨x, hx⟩ := hT
      exact hconformal _ ⟨x, hx⟩ hclique
    obtain ⟨j, g, hg⟩ := CosetPoint.conformal_lift (chartGraph P.chart)
      (fun j => Set.range (P.chart j)) oldConformal (fun x => {i | x ∈ carriers i})
      groupOn hinter (by decide) hcontr Sfin hnonempty hclique
    refine ⟨(j, g), fun x hx => ?_⟩
    have hxfin : x ∈ Sfin := by
      change x ∈ (Sfin : Set Q.Points)
      rwa [hSfin]
    obtain ⟨hm, he⟩ := hg x hxfin
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, (congrArg (fun t => CosetPoint.ofPosition (H := H) t g) hb).trans he.symm⟩
  · apply Closed.inter _ (proj.pull_closed hclosed)
    intro i
    exact CosetPoint.prune_is_closed (P.chart i.1) (hsep.closed_left i.1) (hsep.closed_right i.1)
      (by intro x hx; exact htriv hx) i.2
  · intro i hi x hm
    refine ⟨?_, ?_⟩
    · apply CosetPoint.chartAt_subset_prune (P.chart i.1) _ hm
      change Set.range (P.chart i.1) ⊆ if assign i.2 then L else R
      rw [← hi.2]
      exact cls_side
    · obtain ⟨b, rfl⟩ := hm
      exact hactive i.1 hi.1 ⟨b, rfl⟩
  · intro n _ c hc hkeep i j hi hj
    obtain ⟨g, hg, _, _⟩ := loc c hc
    exact CosetPoint.prune_no_crossing (by intro x hx; exact htriv hx)
      (hkeep i).1 (hkeep j).1 hi hj ⟨g, hg i, hg j⟩

end ProjectedPicture

end RamseyGroups
