module

public import Groups.PartiteCoordinateSeparation
public import Groups.PartiteConformality
public import Groups.TracePartition

public section

namespace RamseyGroups.ProjectedPicture

variable {A B C K : Type} [Finite A] [Finite B] [Finite C] [Finite K] [Nonempty K]

omit [Finite C] in
/-- The local step resolves one footprint and preserves the three geometric
invariants needed by the outer construction. -/
theorem exists_partite_step (base : Set (B ↪ C)) (patterns : Set (A ↪ B))
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (unique : CompatibleBaseMarks base patterns) (P : ProjectedPicture B C)
    (hP : P.OverBase base) (hO : P.HasAllowedOverlaps patterns) (hC : P.Conformal)
    (hS : P.HasClosedSeparations patterns) {s : Set C} (hs : s ∈ baseFootprints base patterns) :
    ∃ Q : ProjectedPicture B C, Q.OverBase base ∧ Q.HasAllowedOverlaps patterns ∧
      Q.Conformal ∧ Q.HasClosedSeparations patterns ∧ P.Resolves Q patterns K s := by
  obtain ⟨j₀, hj₀, p₀, hp₀, rfl⟩ := hs
  let α := p₀.trans j₀
  have hα : (j₀ ∘ p₀ : A → C) = α := rfl
  obtain ⟨V, e, _, hV, hVO, hVC, hVS, hVT⟩ :=
    FreeAttachment.exists_trace_completion P j₀ hα hp₀ base hbase hj₀ hP hO hC hS
  have hparam (i : V.Index) (_ : i ∈ V.active) (p : A ↪ B) (hp : p ∈ patterns)
      (he : Set.range (V.project ∘ (V.chart i ∘ p)) = Set.range α) :
      (V.project ∘ (V.chart i ∘ p)) = α :=
    unique (hV i) hj₀ hp hp₀ he
  obtain ⟨I, hI, hne, hresolve⟩ :=
    PartitePower.exists_resolving_power p₀ j₀ hα K hparam
  let _ : Fintype I := hI
  let _ : Nonempty I := hne
  let Q := PartitePower.picture (P := V) (patterns := patterns) (I := I) p₀ j₀ hα
  refine ⟨Q, PartitePower.picture_over_base p₀ j₀ hα hV hj₀,
    PartitePower.hasAllowedOverlaps p₀ j₀ hα hbase hV hp₀ hj₀ hVO,
    PartitePower.conformal p₀ j₀ hα hbase hV hp₀ hj₀ hVT hVC,
    PartitePower.hasClosedSeparations p₀ j₀ hα hbase hV hp₀ hj₀ hVO hVS hVT hVC, ?_⟩
  intro colour
  obtain ⟨f, hf⟩ := hresolve colour
  refine ⟨e.trans f, ?_⟩
  have he (t : Set P.Points) : (e.trans f).point '' t = f.point '' (e.point '' t) :=
    (Set.image_image (f := e.point) (g := f.point) (s := t)).symm
  rw [hα]
  simpa only [he] using e.pull_mono hf

/-- Applying all partite steps over a normalized base gives a separable,
conformal Ramsey picture. -/
theorem exists_partite_ramsey_picture (base : Set (B ↪ C)) (patterns : Set (A ↪ B))
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (unique : CompatibleBaseMarks base patterns)
    (hramsey : ∀ colour : Set C → K, ∃ j ∈ base,
      ∀ p ∈ patterns, ∀ q ∈ patterns, colour (Set.range (j ∘ p)) = colour (Set.range (j ∘ q))) :
    ∃ Q : ProjectedPicture B C, Q.OverBase base ∧ Q.HasAllowedOverlaps patterns ∧
      Q.Conformal ∧ Q.HasClosedSeparations patterns ∧ Q.HasRamseyActiveCharts patterns K := by
  let invariant (P : ProjectedPicture B C) : Prop :=
    P.OverBase base ∧ P.HasAllowedOverlaps patterns ∧ P.Conformal ∧ P.HasClosedSeparations patterns
  let P := disjointBase base
  have hP : invariant P := ⟨disjointBase_overBase base, disjointBase_hasAllowedOverlaps base patterns,
    disjointBase_conformal base, disjointBase_hasClosedSeparations base patterns⟩
  obtain ⟨Q, ⟨hQ, hO, hC, hS⟩, hr⟩ :=
    exists_ramsey_picture_of_partite_step base patterns invariant hramsey
      (fun V ⟨hV, hVO, hVC, hVS⟩ s hs => by
        obtain ⟨W, hW, hWO, hWC, hWS, hresolve⟩ :=
          exists_partite_step (K := K) base patterns hbase unique V hV hVO hVC hVS hs
        exact ⟨W, ⟨hW, hWO, hWC, hWS⟩, hresolve⟩)
      P hP (disjointBase_overBase base) (disjointBase_lifts base)
  exact ⟨Q, hQ, hO, hC, hS, hr⟩

end RamseyGroups.ProjectedPicture
