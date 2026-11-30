module

public import Groups.FreeAttachment

@[expose] public section

namespace RamseyGroups.ProjectedPicture

variable {A B C : Type}

/-- The trace of a chart over the chosen footprint is contained in a marked
copy over that footprint. -/
def ChartTraceCovered (P : ProjectedPicture B C) (patterns : Set (A ↪ B))
    (α : A ↪ C) (k : P.Index) : Prop :=
  ∃ l p, p ∈ patterns ∧ (P.project ∘ (P.chart l ∘ p)) = α ∧
    Set.range (P.chart k) ∩ P.project ⁻¹' Set.range α ⊆ Set.range (P.chart l ∘ p)

def TraceComplete (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) (α : A ↪ C) : Prop :=
  ∀ k, P.ChartTraceCovered patterns α k

theorem TraceComplete.clique_covered {P : ProjectedPicture B C}
    {patterns : Set (A ↪ B)} {α : A ↪ C} (hP : P.TraceComplete patterns α)
    (hconformal : P.Conformal) {S : Set P.Points} (hs : S.Nonempty)
    (hc : (chartGraph P.chart).IsClique S) (htrace : S ⊆ P.project ⁻¹' Set.range α) :
    ∃ (e : A → P.Points), (P.project ∘ e) = α ∧
      (∃ l p, p ∈ patterns ∧ e = P.chart l ∘ p) ∧ S ⊆ Set.range e := by
  obtain ⟨k, hk⟩ := hconformal S hs hc
  obtain ⟨l, p, hp, hproj, hsubset⟩ := hP k
  exact ⟨P.chart l ∘ p, hproj, ⟨l, p, hp, rfl⟩, fun _ hx => hsubset ⟨hk hx, htrace hx⟩⟩

theorem ChartTraceCovered.map {P Q : ProjectedPicture B C} {patterns : Set (A ↪ B)}
    {α : A ↪ C} {k : P.Index} (h : P.ChartTraceCovered patterns α k) (e : Embedding P Q) :
    Q.ChartTraceCovered patterns α (e.index k) := by
  obtain ⟨l, p, hp, hproj, hsub⟩ := h
  refine ⟨e.index l, p, hp, ?_, ?_⟩
  · funext a
    change Q.project (Q.chart (e.index l) (p a)) = α a
    rw [← e.map_chart, e.map_project]
    exact congrFun hproj a
  · rintro _ ⟨⟨b, rfl⟩, hb⟩
    change Q.project (Q.chart (e.index k) b) ∈ Set.range α at hb
    rw [← e.map_chart, e.map_project] at hb
    obtain ⟨a, ha⟩ := hsub ⟨⟨b, rfl⟩, hb⟩
    refine ⟨a, ?_⟩
    exact (e.map_chart l (p a)).symm.trans <| (congrArg e.point ha).trans (e.map_chart k b)

private theorem chartTraceCovered_of_eq {P : ProjectedPicture B C} {patterns : Set (A ↪ B)}
    {α : A ↪ C} {j : B ↪ C} {p : A ↪ B} (hp : p ∈ patterns)
    (hα : (j ∘ p : A → C) = α) (k : P.Index) (hk : P.projectedChart k = j) :
    P.ChartTraceCovered patterns α k := by
  refine ⟨k, p, hp, ?_, ?_⟩
  · rw [← hα, ← hk]
    rfl
  · rintro _ ⟨⟨b, rfl⟩, a, ha⟩
    have hh : j (p a) = j b := by
      have hkb : j b = P.project (P.chart k b) := congrArg (fun f : B ↪ C => f b) hk.symm
      exact (congrFun hα a).trans (ha.trans hkb.symm)
    exact ⟨a, congrArg (P.chart k) (j.injective hh)⟩

namespace FreeAttachment

variable [Finite B] (P : ProjectedPicture B C) (i : P.Index)
variable {patterns : Set (A ↪ B)} {α : A ↪ C} {p : A ↪ B} (j : B ↪ C)
variable (hα : (j ∘ p : A → C) = α) (hp : p ∈ patterns)

def traceOverlap (p : A ↪ B) (a b : B) : Prop :=
  a ∈ Set.range p ∧ j a = P.project (P.chart i b)

omit [Finite B] in
include hp in
theorem traceOverlap_allowed
    (hall : AllowedOverlap patterns (fun a b => j a = P.project (P.chart i b))) :
    AllowedOverlap patterns (traceOverlap P i j p) :=
  hall.restrict_left (AllowedOverlap.allowed_domain_of_mark hp)

omit [Finite B] in
theorem traceOverlap_project {p : A ↪ B} ⦃a b : B⦄ (h : traceOverlap P i j p a b) :
    P.project (P.chart i b) = j a := h.2.symm

include hp in
/-- Attach a chart over the fixed base mark by identifying exactly the
coordinates in that mark visible in the selected old chart. -/
noncomputable def completeTrace
    (hall : AllowedOverlap patterns (fun a b => j a = P.project (P.chart i b))) :
    ProjectedPicture B C :=
  picture P i (traceOverlap_allowed P i j hp hall) j (traceOverlap_project P i j)

include hα in
theorem completeTrace_covers_new
    (hall : AllowedOverlap patterns (fun a b => j a = P.project (P.chart i b))) :
    (completeTrace P i j hp hall).ChartTraceCovered patterns α (.inr ()) := by
  apply chartTraceCovered_of_eq hp hα
  ext b
  exact newProject_gluedPoint P i (traceOverlap_allowed P i j hp hall) j (traceOverlap_project P i j) b

include hα in
theorem completeTrace_covers_old
    (hall : AllowedOverlap patterns (fun a b => j a = P.project (P.chart i b))) :
    (completeTrace P i j hp hall).ChartTraceCovered patterns α (.inl i) := by
  let Q := completeTrace P i j hp hall
  let hR := traceOverlap_allowed P i j hp hall
  refine ⟨.inr (), p, hp, ?_, ?_⟩
  · funext a
    change Q.project (Q.chart (.inr ()) (p a)) = α a
    rw [show Q.project (Q.chart (.inr ()) (p a)) = j (p a) from
      newProject_gluedPoint P i hR j (traceOverlap_project P i j) _]
    exact congrFun hα a
  · rintro _ ⟨⟨b, rfl⟩, a, ha⟩
    change α a = P.project (P.chart i b) at ha
    have hab : traceOverlap P i j p (p a) b := ⟨⟨a, rfl⟩, (congrFun hα a).trans ha⟩
    exact ⟨a, gluedPoint_of_related P i hR hab⟩

omit [Finite B] in
private theorem active_trans {P Q R : ProjectedPicture B C} (e : Embedding P Q) (f : Embedding Q R)
    (he : Q.active = e.index '' P.active) (hf : R.active = f.index '' Q.active) :
    R.active = (e.trans f).index '' P.active := by
  rw [hf, he, Set.image_image]
  rfl

include hα hp in
private theorem completion_partial (base : Set (B ↪ C))
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hj : j ∈ base) (hP : P.OverBase base) (hO : P.HasAllowedOverlaps patterns)
    (hC : P.Conformal) (hS : P.HasClosedSeparations patterns) (F : Finset P.Index) :
    ∃ (Q : ProjectedPicture B C) (e : Embedding P Q),
      Q.active = e.index '' P.active ∧ Q.OverBase base ∧ Q.HasAllowedOverlaps patterns ∧
      Q.Conformal ∧ Q.HasClosedSeparations patterns ∧
      ∀ k : Q.Index, (∃ l : P.Index, l ∉ F ∧ e.index l = k) ∨ Q.ChartTraceCovered patterns α k := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨P, .refl P, by simp [Embedding.refl], hP, hO, hC, hS,
      fun k => Or.inl ⟨k, Finset.notMem_empty _, rfl⟩⟩
  | @insert next F _ ih =>
    obtain ⟨Q, e, he, hQ, hQO, hQC, hQS, hcovered⟩ := ih
    let k := e.index next
    have hall : AllowedOverlap patterns (fun a b => j a = Q.project (Q.chart k b)) :=
      hbase j hj (Q.projectedChart k) (hQ k)
    let hR := traceOverlap_allowed Q k j hp hall
    let hproj := traceOverlap_project (p := p) Q k j
    let R := picture Q k hR j hproj
    let f := embedding Q k hR j hproj
    refine ⟨R, e.trans f, active_trans e f he rfl, overBase Q k hR j hproj hQ hj,
      hasAllowedOverlaps Q k hR j hproj hQO, conformal Q k hR j hproj hQC,
      hasClosedSeparations Q k hR j hproj hQO hQS, ?_⟩
    rintro (l | ⟨⟩)
    · rcases hcovered l with ⟨m, hm, rfl⟩ | hc
      · by_cases hm' : m = next
        · subst m
          exact Or.inr (completeTrace_covers_old Q k j hα hp hall)
        · exact Or.inl ⟨m, fun h => (Finset.mem_insert.mp h).elim hm' hm, rfl⟩
      · exact Or.inr (hc.map f)
    · exact Or.inr (completeTrace_covers_new Q k j hα hp hall)

include hα hp in
/-- Complete all traces by finitely many free attachments. The old active
charts provide exactly the active charts of the resulting picture. -/
theorem exists_trace_completion (base : Set (B ↪ C))
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hj : j ∈ base) (hP : P.OverBase base) (hO : P.HasAllowedOverlaps patterns)
    (hC : P.Conformal) (hS : P.HasClosedSeparations patterns) :
    ∃ (Q : ProjectedPicture B C) (e : Embedding P Q),
      Q.active = e.index '' P.active ∧ Q.OverBase base ∧ Q.HasAllowedOverlaps patterns ∧
      Q.Conformal ∧ Q.HasClosedSeparations patterns ∧ Q.TraceComplete patterns α := by
  classical
  let : Fintype P.Index := Fintype.ofFinite _
  obtain ⟨Q, e, he, hQ, hQO, hQC, hQS, hcomplete⟩ :=
    completion_partial P j hα hp base hbase hj hP hO hC hS Finset.univ
  refine ⟨Q, e, he, hQ, hQO, hQC, hQS, ?_⟩
  intro k
  rcases hcomplete k with ⟨l, hl, _⟩ | hk
  · exact (hl (Finset.mem_univ _)).elim
  · exact hk

end FreeAttachment

end RamseyGroups.ProjectedPicture
