module

public import Groups.PictureIteration
public import Groups.OverlapNormalization

@[expose] public section

namespace RamseyGroups.ProjectedPicture

open AllowedOverlap

variable {A B C : Type}

/-- Within a chart, each base footprint has at most one trace. -/
def trace (P : ProjectedPicture B C) (s : Set C) (i : P.Index) : Set P.Points :=
  Set.range (P.chart i) ∩ P.project ⁻¹' s

theorem project_injOn_chart (P : ProjectedPicture B C) (i : P.Index) :
    Set.InjOn P.project (Set.range (P.chart i)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
  exact congrArg (P.chart i) (P.project_injective i he)

theorem trace_eq_of_project_image (P : ProjectedPicture B C) {s : Set C}
    {i : P.Index} {T : Set P.Points} (hT : T ⊆ Set.range (P.chart i))
    (hs : P.project '' T = s) : P.trace s i = T := by
  apply Set.Subset.antisymm
  · intro x hx
    have hm : P.project x ∈ P.project '' T := hs ▸ hx.2
    obtain ⟨y, hy, hxy⟩ := hm
    exact P.project_injOn_chart i (hT hy) hx.1 hxy ▸ hy
  · intro x hx
    exact ⟨hT hx, hs ▸ ⟨x, hx, rfl⟩⟩

/-- Two indices with a trace over the current footprint agree exactly when
their traces coincide and their allowed maps agree on its closure. -/
def AgreeingTrace (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) (s : Set C)
    (i j : P.Index) : Prop :=
  P.trace s i = P.trace s j ∧ AgreesOn (P.chart i) (P.chart j) patterns (P.trace s i)

theorem AgreeingTrace.refl [Finite B] (P : ProjectedPicture B C) (patterns : Set (A ↪ B))
    (s : Set C) (i : P.Index) : P.AgreeingTrace patterns s i i :=
  ⟨rfl, AgreesOn.refl ..⟩

theorem AgreeingTrace.symm [Finite B] {P : ProjectedPicture B C} {patterns : Set (A ↪ B)}
    {s : Set C} {i j : P.Index} (h : P.AgreeingTrace patterns s i j) :
    P.AgreeingTrace patterns s j i := by
  have hj : P.trace s i ⊆ Set.range (P.chart j) := by
    rw [h.1]
    exact Set.inter_subset_left
  exact ⟨h.1.symm, h.1 ▸ h.2.symm Set.inter_subset_left hj⟩

theorem AgreeingTrace.trans [Finite B] {P : ProjectedPicture B C} {patterns : Set (A ↪ B)}
    {s : Set C} {i j k : P.Index} (hij : P.AgreeingTrace patterns s i j)
    (hjk : P.AgreeingTrace patterns s j k) : P.AgreeingTrace patterns s i k := by
  have hj : P.trace s i ⊆ Set.range (P.chart j) := by
    rw [hij.1]
    exact Set.inter_subset_left
  exact ⟨hij.1.trans hjk.1, hij.2.trans (hij.1.symm ▸ hjk.2) Set.inter_subset_left hj⟩

/-- Use one class for charts without the footprint. A chart with the footprint
is assigned to its equivalence class of agreement on the actual trace. -/
noncomputable def traceClass (P : ProjectedPicture B C) (patterns : Set (A ↪ B))
    (s : Set C) (i : P.Index) : Option (Set P.Index) := by
  classical
  exact if P.project '' P.trace s i = s then some {j | P.AgreeingTrace patterns s i j} else none

theorem traceClass_eq_of_agreeing [Finite B] {P : ProjectedPicture B C}
    {patterns : Set (A ↪ B)} {s : Set C} {i j : P.Index}
    (h : P.AgreeingTrace patterns s i j) : P.traceClass patterns s i = P.traceClass patterns s j := by
  classical
  have he : {k | P.AgreeingTrace patterns s i k} = {k | P.AgreeingTrace patterns s j k} := by
    ext k
    exact ⟨h.symm.trans, h.trans⟩
  unfold traceClass
  simp only [← h.1, he]

theorem agreeing_of_traceClass_eq [Finite B] {P : ProjectedPicture B C}
    {patterns : Set (A ↪ B)} {s : Set C} {i j : P.Index}
    (hi : P.project '' P.trace s i = s) (hj : P.project '' P.trace s j = s)
    (hclass : P.traceClass patterns s i = P.traceClass patterns s j) :
    P.AgreeingTrace patterns s i j := by
  classical
  have he : {k | P.AgreeingTrace patterns s i k} = {k | P.AgreeingTrace patterns s j k} := by
    simpa [traceClass, hi, hj] using hclass
  have hjmem : j ∈ {k | P.AgreeingTrace patterns s j k} := AgreeingTrace.refl P patterns s j
  change j ∈ {k | P.AgreeingTrace patterns s i k}
  rwa [he]

/-- A common image of a mark in the base has a common parametrization. The
condition follows from strictly increasing charts and patterns. -/
def CompatibleBaseMarks (base : Set (B ↪ C)) (patterns : Set (A ↪ B)) : Prop :=
  ∀ ⦃j k p q⦄, j ∈ base → k ∈ base → p ∈ patterns → q ∈ patterns →
    Set.range (j ∘ p) = Set.range (k ∘ q) → (j ∘ p) = (k ∘ q)

theorem agreesOn_of_shared_mark [Finite B] {P : ProjectedPicture B C}
    {base : Set (B ↪ C)} {patterns : Set (A ↪ B)}
    (hP : P.OverBase base) (hcomp : CompatibleBaseMarks base patterns)
    {i j : P.Index} {M T : Set P.Points} (hi : M ∈ P.marks patterns i)
    (hj : M ∈ P.marks patterns j) (hT : T ⊆ M) :
    AgreesOn (P.chart i) (P.chart j) patterns T := by
  obtain ⟨p, hp, himg⟩ := hi
  obtain ⟨q, hq, hjimg⟩ := hj
  have projEq : Set.range (P.projectedChart i ∘ p) = Set.range (P.projectedChart j ∘ q) := by
    change Set.range (P.project ∘ (P.chart i ∘ p)) = Set.range (P.project ∘ (P.chart j ∘ q))
    rw [Set.range_comp P.project (P.chart i ∘ p), Set.range_comp P.project (P.chart j ∘ q),
      himg, hjimg]
  have equalInBase := hcomp (hP i) (hP j) hp hq projEq
  apply agreesOn_of_common_mark hp hq _ (himg.symm ▸ hT)
  intro a
  have hm : P.chart i (p a) ∈ Set.range (P.chart j ∘ q) := hjimg.symm ▸ himg ▸ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := hm
  have he : P.project (P.chart j (q b)) = P.project (P.chart j (q a)) :=
    (congrArg P.project hb).trans (congrFun equalInBase a)
  have hqb : q b = q a := P.project_injective j he
  exact hb.symm.trans (congrArg (P.chart j) hqb)

/-- Any two charts sharing a mark that covers the current footprint belong
to the same trace class. -/
theorem traceClass_eq_of_shared_mark [Finite B] {P : ProjectedPicture B C}
    {base : Set (B ↪ C)} {patterns : Set (A ↪ B)}
    (hP : P.OverBase base) (hcomp : CompatibleBaseMarks base patterns)
    {i j : P.Index} {M : Set P.Points} {s : Set C}
    (hi : M ∈ P.marks patterns i) (hj : M ∈ P.marks patterns j)
    (hs : s ⊆ P.project '' M) : P.traceClass patterns s i = P.traceClass patterns s j := by
  let T := M ∩ P.project ⁻¹' s
  have hsub {k : P.Index} (hk : M ∈ P.marks patterns k) : M ⊆ Set.range (P.chart k) := by
    obtain ⟨p, hp, rfl⟩ := hk
    exact Set.range_comp_subset_range _ _
  have proj : P.project '' T = s := by
    ext x
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hs hx
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
  have hTi := P.trace_eq_of_project_image (Set.inter_subset_left.trans (hsub hi)) proj
  have hTj := P.trace_eq_of_project_image (Set.inter_subset_left.trans (hsub hj)) proj
  apply traceClass_eq_of_agreeing
  exact ⟨hTi.trans hTj.symm, hTi.symm ▸ agreesOn_of_shared_mark hP hcomp hi hj Set.inter_subset_left⟩

end RamseyGroups.ProjectedPicture
