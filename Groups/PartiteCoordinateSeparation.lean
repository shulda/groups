module

public import Groups.PartitePowerGeometry
public import Groups.PartiteOwnerClosure
public import Groups.FreeAttachment
public import Groups.TraceCompletion

@[expose] public section

namespace RamseyGroups.ProjectedPicture.PartitePower

open Combinatorics

variable {A B C I : Type} {P : ProjectedPicture B C}
  {patterns : Set (A ↪ B)} {α : A ↪ C}

def side (L R : Set P.Points) (s : Bool) : Set P.Points :=
  if s then L else R

noncomputable def letterSide (L : Set P.Points) (e : A → P.Points) : Bool := by
  classical
  exact decide (Set.range e ⊆ L)

private theorem letter_mem_side {L R : Set P.Points} (hs : P.ClosedSeparation patterns L R)
    {J : Set P.Index} (e : Letter P patterns α J) (a : A) :
    e.val a ∈ side L R (letterSide L e.val) := by
  classical
  by_cases h : Set.range e.val ⊆ L
  · simpa [side, letterSide, h] using h ⟨a, rfl⟩
  · obtain ⟨j, _, p, _, he⟩ := e.property.2
    rcases hs.charts j with hj | hj
    · exact (h (by rw [he]; exact (Set.range_comp_subset_range _ _).trans hj)).elim
    · have hmem : e.val a ∈ R := hj ⟨p a, (congrFun he a).symm⟩
      simpa [side, letterSide, h] using hmem

/-- Extend a side of a separation by reading one coordinate on common rows.
On private vertices read the original point at a variable coordinate, or
place the full private part on the side containing the constant letter. -/
noncomputable def coordinateSide (p₀ : A ↪ B) (t : I) (L R : Set P.Points) (s : Bool) :
    Set (Point P patterns α p₀ I) :=
  {x | match x with
    | .inl row => row.val.2 t ∈ side L R s
    | .inr (.inl (line, x)) => match line.idxFun t with
      | none => x.val ∈ side L R s
      | some e => letterSide L e.val = s
    | .inr (.inr (word, _)) => letterSide L (word t).val = s}

theorem mem_coordinateSide_of_read (p₀ : A ↪ B) {t : I} {L R : Set P.Points}
    {s : Bool} {x : Point P patterns α p₀ I} {y : P.Points} (h : read p₀ t x = some y) :
    x ∈ coordinateSide p₀ t L R s ↔ y ∈ side L R s := by
  cases x with
  | inl row =>
      have he := Option.some.inj h
      change row.val.2 t ∈ side L R s ↔ y ∈ side L R s
      rw [he]
  | inr _ => contradiction

theorem mem_coordinateSide_line_var (p₀ : A ↪ B) {t : I} {L R : Set P.Points}
    {s : Bool} {line : Line (ActiveLetter P patterns α) I} (ht : line.idxFun t = none)
    (x : P.Points) :
    linePoint p₀ line x ∈ coordinateSide p₀ t L R s ↔ x ∈ side L R s := by
  classical
  by_cases hx : ∃ a : A, P.project x = α a
  · obtain ⟨a, ha⟩ := hx
    rw [linePoint_fibre p₀ line (⟨x, ha⟩ : Fibre P α a)]
    simp [coordinateSide, rowOnLine, ht]
  · simp [linePoint, hx, coordinateSide, ht]

private theorem mem_coordinateSide_line_const (p₀ : A ↪ B) {t : I} {L R : Set P.Points}
    {s : Bool} {line : Line (ActiveLetter P patterns α) I}
    {e : ActiveLetter P patterns α} (ht : line.idxFun t = some e)
    (x : P.Points) :
    linePoint p₀ line x ∈ coordinateSide p₀ t L R s ↔
      (∃ y ∈ side L R s, read p₀ t (linePoint p₀ line x) = some y) ∨
        (P.project x ∉ Set.range α ∧ letterSide L e.val = s) := by
  classical
  by_cases hx : ∃ a : A, P.project x = α a
  · obtain ⟨a, ha⟩ := hx
    rw [linePoint_fibre p₀ line (⟨x, ha⟩ : Fibre P α a)]
    simp [coordinateSide, rowOnLine, read, ht,
      show P.project x ∈ Set.range α from ⟨a, ha.symm⟩]
  · have hm : P.project x ∉ Set.range α := fun ⟨a, ha⟩ => hx ⟨a, ha.symm⟩
    simp [linePoint, hx, coordinateSide, read, ht, hm]

private theorem mem_coordinateSide_product (p₀ : A ↪ B) {t : I} {L R : Set P.Points}
    {s : Bool} (w : I → AnyLetter P patterns α) (b : B) :
    productPoint p₀ w b ∈ coordinateSide p₀ t L R s ↔
      (∃ y ∈ side L R s, read p₀ t (productPoint p₀ w b) = some y) ∨
        (b ∉ Set.range p₀ ∧ letterSide L (w t).val = s) := by
  classical
  by_cases hb : ∃ a, p₀ a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [productPoint_mark]
    simp [coordinateSide, wordPoint, read]
  · simp [coordinateSide, read, productPoint, hb,
      show b ∉ Set.range p₀ from hb]

variable [Finite A] [Finite B] [Finite I]
  (p₀ : A ↪ B) (j₀ : B ↪ C) (hα : (j₀ ∘ p₀ : A → C) = α)

private theorem coordinate_preimage_allowed {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    {S : Set P.Points} (hS : P.Closed patterns S) (t : I) (i : Index P patterns α I) :
    let Q := picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα
    AllowedOverlap.IsAllowedDomain patterns
      {b | ∃ y ∈ S, read p₀ t (Q.chart i b) = some y} := by
  obtain ⟨k, hk, hcov⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t i
  have h := hk.allowed_preimage_of_graph (hS k)
  convert h using 1
  ext b
  constructor
  · rintro ⟨y, hy, hr⟩
    obtain ⟨c, rfl⟩ := hcov _ _ hr
    exact ⟨c, hy, hr⟩
  · rintro ⟨c, hc, hr⟩
    exact ⟨P.chart k c, hc, hr⟩

/-- Every closed separation of the input extends along each coordinate. -/
theorem coordinate_closedSeparation {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    {L R : Set P.Points} (hs : P.ClosedSeparation patterns L R) (t : I) :
    (picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα).ClosedSeparation patterns
      (coordinateSide p₀ t L R true) (coordinateSide p₀ t L R false) := by
  classical
  let Q := picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα
  have hclosed (s : Bool) : P.Closed patterns (side L R s) := by
    cases s
    · exact hs.closed_right
    · exact hs.closed_left
  have constant (i : Index P patterns α I) (activeDomain : Set B)
      (taking : Bool)
      (membership : ∀ b s, Q.chart i b ∈ coordinateSide p₀ t L R s ↔
        (∃ y ∈ side L R s, read p₀ t (Q.chart i b) = some y) ∨
          (b ∉ activeDomain ∧ taking = s))
      (reading : ∀ b ∈ activeDomain,
        ∃ y ∈ side L R taking, read p₀ t (Q.chart i b) = some y) :
      (∀ s, AllowedOverlap.IsAllowedDomain patterns (Q.chart i ⁻¹' coordinateSide p₀ t L R s)) ∧
      ∃ s, Set.range (Q.chart i) ⊆ coordinateSide p₀ t L R s := by
    have all (b : B) : Q.chart i b ∈ coordinateSide p₀ t L R taking := by
      by_cases hb : b ∈ activeDomain
      · exact (membership b taking).mpr (Or.inl (reading b hb))
      · exact (membership b taking).mpr (Or.inr ⟨hb, rfl⟩)
    refine ⟨?_, taking, fun x ⟨b, hb⟩ => hb ▸ all b⟩
    intro s
    by_cases h : s = taking
    · subst s
      have he : Q.chart i ⁻¹' coordinateSide p₀ t L R taking = Set.univ :=
        Set.eq_univ_of_forall all
      rw [he]
      exact AllowedOverlap.allowed_univ
    · have he : Q.chart i ⁻¹' coordinateSide p₀ t L R s =
          {b | ∃ y ∈ side L R s, read p₀ t (Q.chart i b) = some y} := by
        ext b
        exact (membership b s).trans (by simp [Ne.symm h])
      rw [he]
      exact coordinate_preimage_allowed p₀ j₀ hα hbase hP hp₀ hj₀ (hclosed s) t i
  have chart (i : Index P patterns α I) :
      (∀ s, AllowedOverlap.IsAllowedDomain patterns (Q.chart i ⁻¹' coordinateSide p₀ t L R s)) ∧
      ∃ s, Set.range (Q.chart i) ⊆ coordinateSide p₀ t L R s := by
    rcases i with ⟨line, j⟩ | w
    · cases ht : line.idxFun t with
      | none =>
          have mem (s : Bool) (b : B) :
              Q.chart (.inl (line, j)) b ∈ coordinateSide p₀ t L R s ↔
                P.chart j b ∈ side L R s := mem_coordinateSide_line_var p₀ ht _
          refine ⟨fun s => ?_, ?_⟩
          · convert hclosed s j using 1
            exact Set.ext (mem s)
          · rcases hs.charts j with hj | hj
            · exact ⟨true, fun x ⟨b, hb⟩ => hb ▸ (mem true b).mpr (hj ⟨b, rfl⟩)⟩
            · exact ⟨false, fun x ⟨b, hb⟩ => hb ▸ (mem false b).mpr (hj ⟨b, rfl⟩)⟩
      | some e =>
          apply constant (.inl (line, j)) (P.chart j ⁻¹' (P.project ⁻¹' Set.range α))
            (letterSide L e.val) (fun b _ => mem_coordinateSide_line_const p₀ ht (P.chart j b))
          rintro b ⟨a, ha⟩
          exact ⟨e.val a, letter_mem_side hs e a,
            (read_line_const p₀ ht).mpr ⟨a, ha.symm, rfl⟩⟩
    · apply constant (.inr w) (Set.range p₀) (letterSide L (w t).val)
        (fun b _ => mem_coordinateSide_product p₀ w b)
      rintro b ⟨a, rfl⟩
      exact ⟨(w t).val a, letter_mem_side hs (w t) a, (read_product p₀).mpr ⟨a, rfl, rfl⟩⟩
  have covers (x : P.Points) : x ∈ L ∨ x ∈ R := by
    change x ∈ L ∪ R
    rw [hs.covers]
    exact Set.mem_univ _
  refine ⟨fun i => (chart i).1 true, fun i => (chart i).1 false, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    rcases x with row | (⟨line, y⟩ | ⟨w, b⟩)
    · exact covers (row.val.2 t)
    · cases ht : line.idxFun t with
      | none =>
          change (match line.idxFun t with
            | none => y.val ∈ L
            | some e => letterSide L e.val = true) ∨ (match line.idxFun t with
            | none => y.val ∈ R
            | some e => letterSide L e.val = false)
          simpa only [ht] using covers y.val
      | some e =>
          change (match line.idxFun t with
            | none => y.val ∈ L
            | some e => letterSide L e.val = true) ∨ (match line.idxFun t with
            | none => y.val ∈ R
            | some e => letterSide L e.val = false)
          rw [ht]
          change letterSide L e.val = true ∨ letterSide L e.val = false
          cases letterSide L e.val <;> decide
    · change letterSide L (w t).val = true ∨ letterSide L (w t).val = false
      cases letterSide L (w t).val <;> decide
  · intro i
    obtain ⟨s, hi⟩ := (chart i).2
    cases s
    · exact Or.inr hi
    · exact Or.inl hi

theorem separates_line_pair {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (hsep : P.HasClosedSeparations patterns)
    (line : Line (ActiveLetter P patterns α) I) (x y : P.Points)
    (hne : linePoint p₀ line x ≠ linePoint p₀ line y)
    (hnadj : ¬ (chartGraph (picture p₀ j₀ hα).chart).Adj
      (linePoint p₀ line x) (linePoint p₀ line y)) :
    ∃ L R, (picture p₀ j₀ hα).ClosedSeparation patterns L R ∧
      linePoint p₀ line x ∈ L \ R ∧ linePoint p₀ line y ∈ R \ L := by
  have hxy : x ≠ y := fun he => hne (congrArg (linePoint p₀ line) he)
  have hno : ¬ (chartGraph P.chart).Adj x y := by
    rintro ⟨_, j, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hnadj ⟨hne, .inl (line, j),
      ⟨a, congrArg (linePoint p₀ line) ha⟩, ⟨b, congrArg (linePoint p₀ line) hb⟩⟩
  obtain ⟨L, R, hLR, hx, hy⟩ := hsep hxy hno
  obtain ⟨t, ht⟩ := line.proper
  refine ⟨coordinateSide p₀ t L R true, coordinateSide p₀ t L R false,
    coordinate_closedSeparation p₀ j₀ hα hbase hP hp₀ hj₀ hLR t, ?_, ?_⟩
  · exact ⟨(mem_coordinateSide_line_var p₀ ht _).mpr hx.1,
      fun h => hx.2 ((mem_coordinateSide_line_var p₀ ht _).mp h)⟩
  · exact ⟨(mem_coordinateSide_line_var p₀ ht _).mpr hy.1,
      fun h => hy.2 ((mem_coordinateSide_line_var p₀ ht _).mp h)⟩

theorem separates_rows {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (hsep : P.HasClosedSeparations patterns)
    (htrace : P.TraceComplete patterns α) (hconf : P.Conformal) (x y : Row P α I)
    (hne : x ≠ y)
    (hnadj : ¬ (chartGraph (picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα).chart).Adj
      (.inl x) (.inl y)) :
    ∃ L R, (picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα).ClosedSeparation
      patterns L R ∧ Sum.inl x ∈ L \ R ∧ Sum.inl y ∈ R \ L := by
  classical
  have hcoord : ∃ t, x.val.2 t ≠ y.val.2 t ∧
      ¬ (chartGraph P.chart).Adj (x.val.2 t) (y.val.2 t) := by
    by_contra! h
    have hw (t : I) : ∃ e : AnyLetter P patterns α, x.val.2 t ∈ Set.range e.val ∧
        y.val.2 t ∈ Set.range e.val := by
      let S : Set P.Points := {x.val.2 t, y.val.2 t}
      have hclique : (chartGraph P.chart).IsClique S := by
        intro u hu v hv huv
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · exact h t huv
        · exact (h t huv.symm).symm
        · exact (huv rfl).elim
      have htraceS : S ⊆ P.project ⁻¹' Set.range α := by
        intro z hz
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨x.val.1, (x.property t).symm⟩
        · exact ⟨y.val.1, (y.property t).symm⟩
      obtain ⟨e, he, ⟨i, p, hp, hep⟩, hS⟩ :=
        htrace.clique_covered hconf (show S.Nonempty from ⟨x.val.2 t, by simp [S]⟩) hclique htraceS
      exact ⟨⟨e, he, i, trivial, p, hp, hep⟩, hS (by simp [S]), hS (by simp [S])⟩
    choose w hwx hwy using hw
    have same_word (z : Row P α I) (hz : ∀ t, z.val.2 t ∈ Set.range (w t).val) :
        productPoint p₀ w (p₀ z.val.1) = .inl z := by
      rw [productPoint_mark]
      apply congrArg Sum.inl
      apply Subtype.ext
      refine Prod.ext (by rfl) (funext fun t => ?_)
      obtain ⟨a, ha⟩ := hz t
      have hzpart : a = z.val.1 := α.injective
        ((congrFun (w t).property.1 a).symm.trans ((congrArg P.project ha).trans (z.property t)))
      exact hzpart ▸ ha
    exact hnadj ⟨fun hxy => hne (Sum.inl.inj hxy), .inr w,
      ⟨p₀ x.val.1, same_word x hwx⟩, ⟨p₀ y.val.1, same_word y hwy⟩⟩
  obtain ⟨t, ht, hno⟩ := hcoord
  obtain ⟨L, R, hLR, hx, hy⟩ := hsep ht hno
  exact ⟨coordinateSide p₀ t L R true, coordinateSide p₀ t L R false,
    coordinate_closedSeparation p₀ j₀ hα hbase hP hp₀ hj₀ hLR t, hx, hy⟩

theorem hasClosedSeparations [Nonempty I] {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (hoverlap : P.HasAllowedOverlaps patterns) (hsep : P.HasClosedSeparations patterns)
    (htrace : P.TraceComplete patterns α) (hconf : P.Conformal) :
    (picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα).HasClosedSeparations patterns := by
  classical
  let Q := picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα
  have separate_private_pair {x y : Q.Points} {o : OwnerTag P patterns α I}
      (hx : owner p₀ x = some o) (hne : x ≠ y) (hnadj : ¬ (chartGraph Q.chart).Adj x y) :
      ∃ L R, Q.ClosedSeparation patterns L R ∧ x ∈ L \ R ∧ y ∈ R \ L := by
    by_cases hy : y ∈ ownerBlock p₀ o
    · have hxb := mem_ownerBlock_of_private p₀ hx
      rcases o with line | word
      · obtain ⟨a, rfl⟩ := hxb
        obtain ⟨b, rfl⟩ := hy
        exact separates_line_pair p₀ j₀ hα hbase hP hp₀ hj₀ hsep line a b hne hnadj
      · exact (hnadj ⟨hne, .inr word, hxb, hy⟩).elim
    · exact separate_private p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap hx hy
  intro x y hne hnadj
  cases hx : owner p₀ x with
  | some o => exact separate_private_pair hx hne hnadj
  | none =>
      cases hy : owner p₀ y with
      | some o =>
          obtain ⟨L, R, hLR, hyl, hxr⟩ :=
            separate_private_pair hy hne.symm (fun hadj => hnadj hadj.symm)
          exact ⟨R, L, hLR.symm, hxr, hyl⟩
      | none =>
          rcases x with rowX | privX
          · rcases y with rowY | privY
            · exact separates_rows p₀ j₀ hα hbase hP hp₀ hj₀ hsep htrace hconf rowX rowY
                (fun h => hne (congrArg Sum.inl h)) hnadj
            · cases privY <;> contradiction
          · cases privX <;> contradiction

end RamseyGroups.ProjectedPicture.PartitePower
