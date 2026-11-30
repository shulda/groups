module

public import Groups.PictureGeometry
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.HalesJewett

@[expose] public section

namespace RamseyGroups.ProjectedPicture.PartitePower

open Combinatorics

variable {A B C I : Type}
variable (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) (α : A ↪ C)

/-- A letter is a part-preserving parametrization of a marked copy over the
chosen footprint, from a specified family of charts. -/
abbrev Letter (J : Set P.Index) :=
  {e : A → P.Points // (P.project ∘ e) = α ∧
    ∃ j ∈ J, ∃ p ∈ patterns, e = P.chart j ∘ p}

abbrev ActiveLetter := Letter P patterns α P.active

abbrev AnyLetter := Letter P patterns α Set.univ

abbrev Fibre (a : A) := {x : P.Points // P.project x = α a}

abbrev Row (I : Type) :=
  {r : A × (I → P.Points) // ∀ i, P.project (r.2 i) = α r.1}

/-- The private vertices of distinct lines and distinct product charts are
disjoint from each other and from the common power of the active parts. -/
abbrev Point (p₀ : A ↪ B) (I : Type) :=
  Row P α I ⊕
    ((Line (ActiveLetter P patterns α) I × {x : P.Points // P.project x ∉ Set.range α}) ⊕
      ((I → AnyLetter P patterns α) × {b : B // b ∉ Set.range p₀}))

abbrev Index (I : Type) :=
  (Line (ActiveLetter P patterns α) I × P.Index) ⊕ (I → AnyLetter P patterns α)

instance [Finite A] [Finite I] : Finite (Line (ActiveLetter P patterns α) I) :=
  Finite.of_injective Line.idxFun (fun _ _ h => Line.ext h)

variable {P patterns α}

def letterAt {J : Set P.Index} (e : Letter P patterns α J) (a : A) :
    Fibre P α a := ⟨e.val a, congrFun e.property.1 a⟩

def rowOnLine (line : Line (ActiveLetter P patterns α) I) (a : A) (x : Fibre P α a) :
    Row P α I :=
  ⟨(a, fun i => (line.idxFun i).elim x.val (fun e => e.val a)), by
    intro i
    cases hi : line.idxFun i with
    | none => exact (by simpa only [hi, Option.elim_none] using x.property)
    | some e =>
        have he : P.project (e.val a) = α a := congrFun e.property.1 a
        simpa only [hi, Option.elim_some] using he⟩

variable (p₀ : A ↪ B) (j₀ : B ↪ C)
variable (hbase : (j₀ ∘ p₀ : A → C) = α)

noncomputable def linePoint (line : Line (ActiveLetter P patterns α) I) (x : P.Points) :
    Point P patterns α p₀ I := by
  classical
  exact if hx : ∃ a : A, P.project x = α a then
    .inl (rowOnLine line _ ⟨x, Classical.choose_spec hx⟩)
  else .inr (.inl (line, ⟨x, fun ⟨a, ha⟩ => hx ⟨a, ha.symm⟩⟩))

theorem linePoint_fibre (line : Line (ActiveLetter P patterns α) I)
    {a : A} (x : Fibre P α a) :
    linePoint p₀ line x.val = .inl (rowOnLine line a x) := by
  classical
  have hx : ∃ b : A, P.project x.val = α b := ⟨a, x.property⟩
  have ha : Classical.choose hx = a := α.injective ((Classical.choose_spec hx).symm.trans x.property)
  unfold linePoint
  rw [dite_eq_left hx]
  apply congrArg Sum.inl
  apply Subtype.ext
  refine Prod.ext ha (funext fun i => ?_)
  cases hi : line.idxFun i
  · simp [rowOnLine, hi]
  · simp [rowOnLine, hi, ha]

theorem linePoint_injective (line : Line (ActiveLetter P patterns α) I) :
    Function.Injective (linePoint p₀ line) := by
  classical
  obtain ⟨i, hi⟩ := line.proper
  let read : Point P patterns α p₀ I → Option P.Points
    | .inl row => some (row.val.2 i)
    | .inr (.inl (_, x)) => some x.val
    | .inr (.inr _) => none
  have hread (x : P.Points) : read (linePoint p₀ line x) = some x := by
    by_cases h : ∃ a : A, P.project x = α a
    · obtain ⟨a, ha⟩ := h
      rw [linePoint_fibre p₀ line (⟨x, ha⟩ : Fibre P α a)]
      simp [read, rowOnLine, hi]
    · simp [linePoint, h, read]
  intro x y he
  exact Option.some.inj ((hread x).symm.trans ((congrArg read he).trans (hread y)))

def wordPoint {J : Set P.Index} (w : I → Letter P patterns α J) (a : A) :
    Point P patterns α p₀ I :=
  .inl ⟨(a, fun i => (w i).val a), fun i => (letterAt (w i) a).property⟩

noncomputable def productPoint (word : I → AnyLetter P patterns α) (b : B) :
    Point P patterns α p₀ I := by
  classical
  exact if h : ∃ a, p₀ a = b then wordPoint p₀ word (Classical.choose h)
    else .inr (.inr (word, ⟨b, h⟩))

theorem productPoint_mark (w : I → AnyLetter P patterns α) (a : A) :
    productPoint p₀ w (p₀ a) = wordPoint p₀ w a := by
  classical
  have h : ∃ a', p₀ a' = p₀ a := ⟨a, rfl⟩
  unfold productPoint
  rw [dite_eq_left h, p₀.injective (Classical.choose_spec h)]

def project : Point P patterns α p₀ I → C
  | .inl row => α row.val.1
  | .inr (.inl (_, x)) => P.project x.val
  | .inr (.inr (_, b)) => j₀ b.val

@[simp]
theorem project_linePoint (line : Line (ActiveLetter P patterns α) I) (x : P.Points) :
    project p₀ j₀ (linePoint p₀ line x) = P.project x := by
  classical
  by_cases h : ∃ a : A, P.project x = α a
  · obtain ⟨a, ha⟩ := h
    rw [linePoint_fibre p₀ line (⟨x, ha⟩ : Fibre P α a)]
    exact ha.symm
  · simp [linePoint, h, project]

include hbase in
@[simp]
theorem project_productPoint (w : I → AnyLetter P patterns α) (b : B) :
    project p₀ j₀ (productPoint p₀ w b) = j₀ b := by
  classical
  by_cases h : ∃ a : A, p₀ a = b
  · obtain ⟨a, rfl⟩ := h
    rw [productPoint_mark]
    exact (congrFun hbase a).symm
  · simp [productPoint, h, project]

variable [Finite A] [Finite B] [Finite I]

/-- The power picture has a whole copy of the input on each line and an
auxiliary chart over each word in all marked letters. -/
noncomputable def picture : ProjectedPicture B C where
  Points := Point P patterns α p₀ I
  Index := Index P patterns α I
  chart
    | .inl (line, k) =>
        (P.chart k).trans ⟨linePoint p₀ line, linePoint_injective p₀ line⟩
    | .inr word => ⟨productPoint p₀ word, fun x y h => j₀.injective (by
        simpa only [project_productPoint p₀ j₀ hbase] using congrArg (project p₀ j₀) h)⟩
  active := {k | ∃ line j, k = .inl (line, j) ∧ j ∈ P.active}
  project := project p₀ j₀
  project_injective := by
    intro k b c h
    cases k with
    | inl pair =>
        change project p₀ j₀ (linePoint p₀ pair.1 (P.chart pair.2 b)) =
          project p₀ j₀ (linePoint p₀ pair.1 (P.chart pair.2 c)) at h
        exact P.project_injective pair.2 (by
          simpa only [Function.comp_apply, project_linePoint] using h)
    | inr w =>
        change project p₀ j₀ (productPoint p₀ w b) = project p₀ j₀ (productPoint p₀ w c) at h
        exact j₀.injective (by simpa only [project_productPoint p₀ j₀ hbase] using h)

noncomputable def lineEmbedding (line : Line (ActiveLetter P patterns α) I) :
    Embedding P (picture (I := I) (P := P) (patterns := patterns) p₀ j₀ hbase) where
  point := ⟨linePoint p₀ line, linePoint_injective p₀ line⟩
  index j := .inl (line, j)
  map_chart _ _ := rfl
  map_active := by
    intro j h
    exact ⟨line, j, rfl, h⟩
  map_project := project_linePoint p₀ j₀ line

theorem picture_over_base {base : Set (B ↪ C)} (hP : P.OverBase base) (hj : j₀ ∈ base) :
    (picture (I := I) (P := P) (patterns := patterns) p₀ j₀ hbase).OverBase base := by
  intro k
  change Index P patterns α I at k
  cases k with
  | inl pair =>
      have he : (picture (P := P) (patterns := patterns) p₀ j₀ hbase).projectedChart (.inl pair) =
          P.projectedChart pair.2 := by
        ext b
        exact project_linePoint p₀ j₀ pair.1 (P.chart pair.2 b)
      rw [he]
      exact hP pair.2
  | inr word =>
      have he : (picture (P := P) (patterns := patterns) p₀ j₀ hbase).projectedChart (.inr word) =
          j₀ := by
        ext b
        exact project_productPoint p₀ j₀ hbase word b
      rw [he]
      exact hj

omit [Finite A] [Finite B] [Finite I] in
theorem linePoint_letter (line : Line (ActiveLetter P patterns α) I)
    (e : ActiveLetter P patterns α) (a : A) :
    linePoint p₀ line (e.val a) = wordPoint p₀ (line e) a := by
  change linePoint p₀ line (letterAt e a).val = _
  rw [linePoint_fibre p₀ line (letterAt e a)]
  apply congrArg Sum.inl
  apply Subtype.ext
  apply Prod.ext (by rfl)
  funext i
  cases hi : line.idxFun i <;> simp [rowOnLine, Line.coe_apply, hi, letterAt]

/-- The power resolves one footprint. The geometric invariants of the power
can be imposed separately, using the product charts and completed traces. -/
theorem exists_resolving_power (K : Type) [Finite K] [Nonempty K]
    (correct_footprint : ∀ i ∈ P.active, ∀ p ∈ patterns,
      Set.range (P.project ∘ (P.chart i ∘ p)) = Set.range α →
        (P.project ∘ (P.chart i ∘ p)) = α) :
    ∃ (I : Type) (_ : Fintype I), Nonempty I ∧
      P.Resolves (picture (I := I) (P := P) (patterns := patterns) p₀ j₀ hbase)
        patterns K (Set.range α) := by
  obtain ⟨I, hI, H⟩ := Line.exists_mono_in_high_dimension (ActiveLetter P patterns α) K
  let : Fintype I := hI
  have hnonempty : Nonempty I := by
    obtain ⟨line, _⟩ := H (fun _ => Classical.choice inferInstance)
    obtain ⟨i, _⟩ := line.proper
    exact ⟨i⟩
  refine ⟨I, hI, hnonempty, fun colour => ?_⟩
  obtain ⟨line, c, hc⟩ := H (fun w => colour (Set.range (wordPoint p₀ w)))
  let e := lineEmbedding p₀ j₀ hbase line
  refine ⟨e, ?_⟩
  have coloured {i : P.Index} (hi : i ∈ P.active) {s : Set P.Points}
      (hs : s ∈ P.marks patterns i) (hproj : P.project '' s = Set.range α) :
      colour (e.point '' s) = c := by
    obtain ⟨p, hp, rfl⟩ := hs
    let a : ActiveLetter P patterns α :=
      ⟨P.chart i ∘ p, correct_footprint i hi p hp ((Set.range_comp _ _).trans hproj),
        i, hi, p, hp, rfl⟩
    have he : e.point '' Set.range (P.chart i ∘ p) = Set.range (wordPoint p₀ (line a)) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun x => linePoint_letter p₀ line a x)
    rw [he]
    exact hc a
  intro i j s t hi hj hs ht hsf htf
  exact (coloured hi hs hsf).trans (coloured hj ht htf).symm

end RamseyGroups.ProjectedPicture.PartitePower
