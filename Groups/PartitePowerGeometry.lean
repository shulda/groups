module

public import Groups.PartitePower

@[expose] public section

namespace RamseyGroups.ProjectedPicture.PartitePower

open Combinatorics

variable {A B C I : Type} {P : ProjectedPicture B C}
  {patterns : Set (A ↪ B)} {α : A ↪ C}

def read (p₀ : A ↪ B) (t : I) : Point P patterns α p₀ I → Option P.Points
  | .inl row => some (row.val.2 t)
  | .inr _ => none

/-- Common rows have no owner. Each private vertex records its line or product chart. -/
def owner (p₀ : A ↪ B) :
    Point P patterns α p₀ I → Option (Line (ActiveLetter P patterns α) I ⊕
      (I → AnyLetter P patterns α))
  | .inl _ => none
  | .inr (.inl (line, _)) => some (.inl line)
  | .inr (.inr (word, _)) => some (.inr word)

theorem owner_linePoint (p₀ : A ↪ B) (line : Line (ActiveLetter P patterns α) I)
    (x : P.Points) :
    owner p₀ (linePoint p₀ line x) = none ∨
      owner p₀ (linePoint p₀ line x) = some (.inl line) := by
  classical
  unfold linePoint
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem owner_productPoint (p₀ : A ↪ B) (word : I → AnyLetter P patterns α)
    (b : B) :
    owner p₀ (productPoint p₀ word b) = none ∨
      owner p₀ (productPoint p₀ word b) = some (.inr word) := by
  classical
  unfold productPoint
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem read_ne_none_iff_owner_none (p₀ : A ↪ B) (t : I) (x : Point P patterns α p₀ I) :
    read p₀ t x ≠ none ↔ owner p₀ x = none := by
  rcases x with row | (line | word) <;> simp [read, owner]

theorem project_of_read (p₀ : A ↪ B) (j₀ : B ↪ C)
    {t : I} {x : Point P patterns α p₀ I} {y : P.Points}
    (h : read p₀ t x = some y) : P.project y = project p₀ j₀ x := by
  cases x with
  | inl row =>
      have he := Option.some.inj h
      rw [← he]
      exact row.property t
  | inr v => contradiction

theorem eq_of_equal_readings (p₀ : A ↪ B) (j₀ : B ↪ C) [Nonempty I]
    {x y : Point P patterns α p₀ I}
    (h : ∀ t, ∃ z, read p₀ t x = some z ∧ read p₀ t y = some z) : x = y := by
  rcases x with rowX | privX
  · rcases y with rowY | privY
    · obtain ⟨t⟩ := ‹Nonempty I›
      obtain ⟨z, hx, hy⟩ := h t
      have hpart : rowX.val.1 = rowY.val.1 := α.injective
        ((project_of_read p₀ j₀ hx).symm.trans (project_of_read p₀ j₀ hy))
      apply congrArg Sum.inl
      apply Subtype.ext
      exact Prod.ext hpart (funext fun s => by
        obtain ⟨_, hx', hy'⟩ := h s
        exact (Option.some.inj hx').trans (Option.some.inj hy').symm)
    · obtain ⟨t⟩ := ‹Nonempty I›
      obtain ⟨z, _, hy⟩ := h t
      contradiction
  · obtain ⟨t⟩ := ‹Nonempty I›
    obtain ⟨z, hx, _⟩ := h t
    contradiction

theorem read_line_var (p₀ : A ↪ B)
    {line : Line (ActiveLetter P patterns α) I} {t : I} (ht : line.idxFun t = none)
    {x y : P.Points} :
    read p₀ t (linePoint p₀ line x) = some y ↔ P.project x ∈ Set.range α ∧ x = y := by
  classical
  by_cases hx : ∃ a, P.project x = α a
  · obtain ⟨a, ha⟩ := hx
    rw [linePoint_fibre p₀ line (⟨x, ha⟩ : Fibre P α a)]
    simp [read, rowOnLine, ht, show P.project x ∈ Set.range α from ⟨a, ha.symm⟩]
  · have hm : P.project x ∉ Set.range α := fun ⟨a, ha⟩ => hx ⟨a, ha.symm⟩
    simp [read, linePoint, hx, hm]

theorem read_line_const (p₀ : A ↪ B)
    {line : Line (ActiveLetter P patterns α) I} {t : I} {e : ActiveLetter P patterns α}
    (ht : line.idxFun t = some e) {x y : P.Points} :
    read p₀ t (linePoint p₀ line x) = some y ↔
      ∃ a, P.project x = α a ∧ e.val a = y := by
  classical
  by_cases hx : ∃ a, P.project x = α a
  · obtain ⟨a, ha⟩ := hx
    rw [linePoint_fibre p₀ line (⟨x, ha⟩ : Fibre P α a)]
    simp only [read, rowOnLine, ht, Option.elim_some, Option.some.injEq]
    exact ⟨fun h => ⟨a, ha, h⟩, fun ⟨b, hb, h⟩ => α.injective (ha.symm.trans hb) ▸ h⟩
  · simp only [linePoint, dite_eq_right hx, read, reduceCtorEq, false_iff]
    rintro ⟨a, ha, _⟩
    exact hx ⟨a, ha⟩

theorem read_product (p₀ : A ↪ B) {t : I} {w : I → AnyLetter P patterns α}
    {b : B} {y : P.Points} :
    read p₀ t (productPoint p₀ w b) = some y ↔ ∃ a, p₀ a = b ∧ (w t).val a = y := by
  classical
  by_cases hb : ∃ a, p₀ a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [productPoint_mark]
    simp [read, wordPoint, p₀.injective.eq_iff]
  · simp only [productPoint, dite_eq_right hb, read, reduceCtorEq, false_iff]
    rintro ⟨a, ha, _⟩
    exact hb ⟨a, ha⟩

variable [Finite A] [Finite B] [Finite I]
  (p₀ : A ↪ B) (j₀ : B ↪ C) (hα : (j₀ ∘ p₀ : A → C) = α)

/-- Every coordinate of a chart on the common power is a partial allowed map
into an input chart. The target chart contains the entire coordinate trace. -/
theorem exists_chart_reading {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (t : I) (i : Index P patterns α I) :
    let Q := picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα
    ∃ k : P.Index,
      AllowedOverlap patterns (fun b c => read p₀ t (Q.chart i b) = some (P.chart k c)) ∧
      ∀ b y, read p₀ t (Q.chart i b) = some y → y ∈ Set.range (P.chart k) := by
  dsimp only
  cases i with
  | inl pair =>
      let j := pair.2
      let line := pair.1
      cases ht : line.idxFun t with
      | none =>
          refine ⟨j, ?_, ?_⟩
          · have hd : P.Closed patterns (P.project ⁻¹' Set.range α) := by
              apply closed_preimage_footprint hbase hP
              exact ⟨j₀, hj₀, p₀, hp₀, congrArg Set.range hα⟩
            have hj := hd j
            unfold AllowedOverlap.IsAllowedDomain at hj
            convert hj using 1
            funext b c
            apply propext
            change read p₀ t (linePoint p₀ line (P.chart j b)) = some (P.chart j c) ↔ _
            rw [read_line_var p₀ ht, (P.chart j).injective.eq_iff]
            rfl
          · intro b y hy
            change read p₀ t (linePoint p₀ line (P.chart j b)) = some y at hy
            exact ⟨b, ((read_line_var p₀ ht).mp hy).2⟩
      | some e =>
          obtain ⟨k, _, p, hp, he⟩ := e.property.2
          refine ⟨k, ?_, ?_⟩
          · have h := (hbase (P.projectedChart j) (hP j) j₀ hj₀).comp
              (AllowedOverlap.mark p₀ p hp₀ hp)
            convert h using 1
            funext b c
            apply propext
            change read p₀ t (linePoint p₀ line (P.chart j b)) = some (P.chart k c) ↔ _
            rw [read_line_const p₀ ht]
            constructor
            · rintro ⟨a, ha, hac⟩
              refine ⟨p₀ a, ha.trans (congrFun hα a).symm, a, rfl, ?_⟩
              exact (P.chart k).injective ((congrFun he a).symm.trans hac)
            · rintro ⟨z, hz, a, rfl, rfl⟩
              exact ⟨a, hz.trans (congrFun hα a), congrFun he a⟩
          · intro b y hy
            change read p₀ t (linePoint p₀ line (P.chart j b)) = some y at hy
            obtain ⟨a, _, ha⟩ := (read_line_const p₀ ht).mp hy
            exact ⟨p a, (congrFun he a).symm.trans ha⟩
  | inr w =>
      obtain ⟨k, _, p, hp, he⟩ := (w t).property.2
      refine ⟨k, ?_, ?_⟩
      · convert AllowedOverlap.mark p₀ p hp₀ hp using 1
        funext b c
        apply propext
        change read p₀ t (productPoint p₀ w b) = some (P.chart k c) ↔ _
        rw [read_product p₀]
        constructor
        · rintro ⟨a, ha, hac⟩
          exact ⟨a, ha, (P.chart k).injective ((congrFun he a).symm.trans hac)⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, ha, congrFun he a⟩
      · intro b y hy
        change read p₀ t (productPoint p₀ w b) = some y at hy
        obtain ⟨a, _, ha⟩ := (read_product p₀).mp hy
        exact ⟨p a, (congrFun he a).symm.trans ha⟩

/-- The overlap in the common power is the intersection of the coordinate
overlaps. All coordinate readings respect the same parts. -/
theorem allowed_common_overlap [Nonempty I] {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (hoverlap : P.HasAllowedOverlaps patterns) (i j : Index P patterns α I) :
    let Q := picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα
    AllowedOverlap patterns
      (fun b c => owner p₀ (Q.chart i b) = none ∧ Q.chart i b = Q.chart j c) := by
  classical
  let Q := picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα
  let : Fintype I := Fintype.ofFinite I
  let R (t : I) (b c : B) :=
    ∃ z, read p₀ t (Q.chart i b) = some z ∧ read p₀ t (Q.chart j c) = some z
  have hr (t : I) : AllowedOverlap patterns (R t) := by
    obtain ⟨k, hk, hcovk⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t i
    obtain ⟨l, hl, hcovl⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t j
    have h := (hk.comp (hoverlap k l)).comp hl.symm
    convert h using 1
    funext b c
    apply propext
    constructor
    · rintro ⟨z, hb, hc⟩
      obtain ⟨d, hd⟩ := hcovk _ _ hb
      obtain ⟨e, he⟩ := hcovl _ _ hc
      exact ⟨e, ⟨d, hb.trans (congrArg some hd).symm, hd.trans he.symm⟩,
        hc.trans (congrArg some he).symm⟩
    · rintro ⟨e, ⟨d, hb, he⟩, hc⟩
      exact ⟨P.chart l e, hb.trans (congrArg some he), hc⟩
  have agree {t u b c d} (h₁ : R t b c) (h₂ : R u b d) : c = d := by
    obtain ⟨x, hbx, hcx⟩ := h₁
    obtain ⟨y, hby, hdy⟩ := h₂
    apply Q.project_injective j
    exact (project_of_read p₀ j₀ hcx).symm.trans
      ((project_of_read p₀ j₀ hbx).trans
        ((project_of_read p₀ j₀ hby).symm.trans (project_of_read p₀ j₀ hdy)))
  have h := AllowedOverlap.coordinate_intersection R hr
    (fun {_ _ _ _ _} h₁ h₂ => agree h₁ h₂)
  convert h using 1
  funext b c
  apply propext
  constructor
  · rintro ⟨howner, he⟩ t
    cases hread : read p₀ t (Q.chart i b) with
    | none => exact ((read_ne_none_iff_owner_none p₀ t _).mpr howner hread).elim
    | some z => exact ⟨z, hread, he ▸ hread⟩
  · intro hread
    obtain ⟨t⟩ := ‹Nonempty I›
    obtain ⟨z, hz, _⟩ := hread t
    exact ⟨(read_ne_none_iff_owner_none p₀ t _).mp (hz ▸ by simp),
      eq_of_equal_readings p₀ j₀ hread⟩

/-- The overlaps in the whole power remain allowed. Distinct owners can
only meet in the common power. Charts on the same line keep their overlap. -/
theorem hasAllowedOverlaps [Nonempty I] {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (hoverlap : P.HasAllowedOverlaps patterns) :
    (picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα).HasAllowedOverlaps patterns := by
  classical
  let Q := picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα
  let tag : Index P patterns α I →
      Line (ActiveLetter P patterns α) I ⊕ (I → AnyLetter P patterns α)
    | .inl (line, _) => .inl line
    | .inr w => .inr w
  have howner (i : Index P patterns α I) (b : B) :
      owner p₀ (Q.chart i b) = none ∨ owner p₀ (Q.chart i b) = some (tag i) := by
    rcases i with ⟨line, j⟩ | w
    · exact owner_linePoint p₀ line (P.chart j b)
    · exact owner_productPoint p₀ w b
  intro i j
  change AllowedOverlap patterns (fun b c => Q.chart i b = Q.chart j c)
  by_cases htag : tag i = tag j
  · rcases i with ⟨line, k⟩ | word <;> rcases j with ⟨line', l⟩ | word'
    · have hline : line = line' := Sum.inl.inj htag
      cases hline
      convert hoverlap k l using 1
      funext b c
      exact propext ((linePoint_injective p₀ line).eq_iff)
    · exact (Sum.inl_ne_inr htag).elim
    · exact (Sum.inr_ne_inl htag).elim
    · have hword : word = word' := Sum.inr.inj htag
      cases hword
      convert AllowedOverlap.identity (marks := patterns) using 1
      funext b c
      exact propext ((Q.chart (.inr word)).injective.eq_iff)
  · have h := allowed_common_overlap p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap i j
    convert h using 1
    funext b c
    apply propext
    refine ⟨fun he => ⟨?_, he⟩, fun h => h.2⟩
    rcases howner i b with hn | hi
    · exact hn
    rcases howner j c with hn | hj
    · exact he.symm ▸ hn
    · exact (htag (Option.some.inj (hi.symm.trans ((congrArg (owner p₀) he).trans hj)))).elim

end RamseyGroups.ProjectedPicture.PartitePower
