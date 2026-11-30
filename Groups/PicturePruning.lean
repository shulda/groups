module

public import Groups.PicturePruneStep
public import Mathlib.Basic.Finite.Sum

public section

namespace RamseyGroups.ProjectedPicture

variable {A B C : Type}

/-- Short induced cycles avoid each pair already processed in the base. -/
private def AvoidsPairs {P Q : ProjectedPicture B C} (π : CycleProjection P Q)
    (kept : Set Q.Points) (F : Finset (P.Points × P.Points)) : Prop :=
  ∀ {n : Nat} [NeZero n] (c : Fin n ↪ Q.Points), Q.IsShortCycle c →
    (∀ i, c i ∈ kept) → ∀ i j, (π.point (c i), π.point (c j)) ∉ F

private theorem zero_ne_two_four : (0 : Fin 4) ≠ 2 := by decide
private theorem zero_ne_two_five : (0 : Fin 5) ≠ 2 := by decide
private theorem zero_nonadjacent_two_four : ¬ CyclicAdjacent (0 : Fin 4) 2 := by decide
private theorem zero_nonadjacent_two_five : ¬ CyclicAdjacent (0 : Fin 5) 2 := by decide

private theorem zero_ne_two {n : Nat} [NeZero n] (hn : n = 4 ∨ n = 5) : (0 : Fin n) ≠ 2 := by
  rcases hn with rfl | rfl
  · exact zero_ne_two_four
  · exact zero_ne_two_five

private theorem zero_nonadjacent_two {n : Nat} [NeZero n] (hn : n = 4 ∨ n = 5) :
    ¬ CyclicAdjacent (0 : Fin n) 2 := by
  rcases hn with rfl | rfl
  · exact zero_nonadjacent_two_four
  · exact zero_nonadjacent_two_five

/-- Sweep over the nonedges of the first picture. Every short induced cycle
in the final closed set would project to a cycle that crossed a separation
already processed. -/
theorem exists_pruned_picture (groups : HasCutoffFiveCosetGroups) (P : ProjectedPicture B C)
    {patterns : Set (A ↪ B)} {r : Nat} (hr : 0 < r)
    (hRamsey : P.HasRamseyActiveCharts patterns (Fin r))
    (hOverlap : P.HasAllowedOverlaps patterns) (hConformal : P.Conformal)
    (hSep : P.HasClosedSeparations patterns) :
    ∃ (Q : ProjectedPicture B C) (_π : CycleProjection P Q) (kept : Set Q.Points),
      Q.HasRamseyActiveCharts patterns (Fin r) ∧ Q.HasAllowedOverlaps patterns ∧ Q.Conformal ∧
      Q.Closed patterns kept ∧ Q.ActiveChartsIn kept ∧
      ∀ {n : Nat} [NeZero n] (c : Fin n ↪ Q.Points), Q.IsShortCycle c → ¬ (∀ i, c i ∈ kept) := by
  classical
  let : Fintype P.Points := Fintype.ofFinite _
  let good (p : P.Points × P.Points) := p.1 ≠ p.2 ∧ ¬ (chartGraph P.chart).Adj p.1 p.2
  have sweep (F : Finset (P.Points × P.Points)) (hgood : ∀ p ∈ F, good p) :
      ∃ (Q : ProjectedPicture B C) (π : CycleProjection P Q) (kept : Set Q.Points),
        Q.HasRamseyActiveCharts patterns (Fin r) ∧ Q.HasAllowedOverlaps patterns ∧ Q.Conformal ∧
        Q.Closed patterns kept ∧ Q.ActiveChartsIn kept ∧ AvoidsPairs π kept F := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨P, .refl P, Set.univ, hRamsey, hOverlap, hConformal,
        fun _ => AllowedOverlap.allowed_univ, fun _ _ => Set.subset_univ _,
        fun _ _ _ _ _ => Finset.notMem_empty _⟩
    | @insert p F hp ih =>
      obtain ⟨Q, π, kept, hQr, hQo, hQconf, hQc, hQa, havoid⟩ :=
        ih (fun q hq => hgood q (Finset.mem_insert_of_mem hq))
      have hpGood := hgood p (Finset.mem_insert_self _ _)
      obtain ⟨L, R, hLR, hL, hR⟩ := hSep hpGood.1 hpGood.2
      obtain ⟨Q', τ, kept', hQ'r, hQ'o, hQ'conf, hQ'c, hQ'a, hsubset, helim⟩ :=
        Q.prune_separation groups hr hQr hQo hQconf (π.pull_separation hLR) hQc hQa
      refine ⟨Q', π.trans τ, kept', hQ'r, hQ'o, hQ'conf, hQ'c, hQ'a, ?_⟩
      intro n _ c hc hkeep i j him
      change (π.point (τ.point (c i)), π.point (τ.point (c j))) ∈ insert p F at him
      rcases Finset.mem_insert.1 him with he | hmem
      · exact helim c hc hkeep i j
          (by
            change π.point (τ.point (c i)) ∈ L \ R
            exact (show π.point (τ.point (c i)) = p.1 from congrArg Prod.fst he).symm ▸ hL)
          (by
            change π.point (τ.point (c j)) ∈ R \ L
            exact (show π.point (τ.point (c j)) = p.2 from congrArg Prod.snd he).symm ▸ hR)
      · obtain ⟨d, hd, he⟩ := τ.map_short_cycle c hc
        have hkeepD (i) : d i ∈ kept := he i ▸ hsubset (hkeep i)
        exact havoid d hd hkeepD i j (by
          rw [he i, he j]
          exact hmem)
  let F : Finset (P.Points × P.Points) := Finset.univ.filter good
  obtain ⟨Q, π, kept, hQr, hQo, hQconf, hQc, hQa, havoid⟩ :=
    sweep F (fun p hp => (Finset.mem_filter.1 hp).2)
  refine ⟨Q, π, kept, hQr, hQo, hQconf, hQc, hQa, ?_⟩
  intro n _ c hc hkeep
  obtain ⟨d, hd, hcomp⟩ := π.map_short_cycle c hc
  apply havoid c hc hkeep 0 2
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _, ?_⟩
  change π.point (c 0) ≠ π.point (c 2) ∧
    ¬ (chartGraph P.chart).Adj (π.point (c 0)) (π.point (c 2))
  rw [← hcomp 0, ← hcomp 2]
  exact ⟨fun h => zero_ne_two hd.1 (d.injective h),
    fun h => zero_nonadjacent_two hd.1 ((hd.2 0 2).1 h)⟩

/-- The final free extension replaces all points outside the kept set. -/
noncomputable def freeExtension (P : ProjectedPicture B C) (kept : Set P.Points) :
    ProjectedPicture B C where
  Points := FreeExtension.Point P.chart kept
  Index := P.Index
  finitePoints := by
    let label : FreeExtension.Point P.chart kept → P.Points ⊕ (P.Index × P.Points)
      | .inl v => .inl v.val
      | .inr ⟨j, b⟩ => .inr (j, P.chart j b.val)
    apply Finite.of_injective label
    rintro (v | ⟨i, b⟩) (w | ⟨j, c⟩) he
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · simp [label] at he
    · simp [label] at he
    · have hlabel := Sum.inr.inj he
      have hij := congrArg Prod.fst hlabel
      dsimp at hij
      subst j
      have hbc : b = c := Subtype.ext ((P.chart i).injective (congrArg Prod.snd hlabel))
      subst c
      rfl
  finiteIndex := inferInstance
  chart := FreeExtension.chartLift P.chart kept
  active := P.active
  project x := P.project (FreeExtension.forget P.chart kept x)
  project_injective i := by
    intro x y he
    apply P.project_injective i
    change P.project (FreeExtension.forget _ _ (FreeExtension.chartLift _ _ _ _)) =
      P.project (FreeExtension.forget _ _ (FreeExtension.chartLift _ _ _ _)) at he
    change P.project (P.chart i x) = P.project (P.chart i y)
    simpa only [FreeExtension.forget_chartLift] using he

/-- Cutoff-five sparse pictures with no induced square or pentagon, relative
to the acyclic coset groups and the supplied closed separations. -/
theorem exists_sparse_from_separations (groups : HasCutoffFiveCosetGroups) (P : ProjectedPicture B C)
    {base : Set (B ↪ C)} (hBase : P.OverBase base)
    {patterns : Set (A ↪ B)} {r : Nat} (hr : 0 < r)
    (hRamsey : P.HasRamseyActiveCharts patterns (Fin r))
    (hOverlap : P.HasAllowedOverlaps patterns) (hConformal : P.Conformal)
    (hSep : P.HasClosedSeparations patterns) :
    ∃ Q : ProjectedPicture B C, Q.OverBase base ∧ Q.HasRamseyActiveCharts patterns (Fin r) ∧
      Q.HasAllowedOverlaps patterns ∧ Q.Conformal ∧
      ∀ {n : Nat} [NeZero n] (c : Fin n ↪ Q.Points), ¬ Q.IsShortCycle c := by
  classical
  obtain ⟨Q, π, kept, hQr, hQo, hQconf, hQc, hQa, hacyclic⟩ :=
    P.exists_pruned_picture groups hr hRamsey hOverlap hConformal hSep
  let F := Q.freeExtension kept
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · have hQbase := π.overBase hBase
    intro j
    have he : F.projectedChart j = Q.projectedChart j := by
      ext b
      have h := FreeExtension.forget_chartLift Q.chart kept (show Q.Index from j) b
      exact congrArg Q.project h
    exact he.symm ▸ hQbase j
  · intro colour
    let extended (s : Set Q.Points) : Fin r :=
      colour (FreeExtension.old Q.chart kept '' (Subtype.val ⁻¹' s))
    obtain ⟨j, hj, hjmono⟩ := hQr extended
    refine ⟨j, hj, ?_⟩
    have hjkept (b : B) : Q.chart j b ∈ kept := hQa j hj ⟨b, rfl⟩
    have eqMark (p : A ↪ B) :
        FreeExtension.old Q.chart kept '' (Subtype.val ⁻¹' Set.range (Q.chart j ∘ p)) =
          Set.range (F.chart j ∘ p) := by
      ext x
      constructor
      · rintro ⟨z, ⟨a, ha⟩, rfl⟩
        exact ⟨a, (FreeExtension.chartLift_of_contained Q.chart kept j hjkept (p a)).trans
          (congrArg (FreeExtension.old Q.chart kept) (Subtype.ext ha))⟩
      · rintro ⟨a, rfl⟩
        exact ⟨⟨Q.chart j (p a), hjkept _⟩, ⟨a, rfl⟩,
          (FreeExtension.chartLift_of_contained Q.chart kept j hjkept (p a)).symm⟩
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    have h := hjmono ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact (congrArg colour (eqMark p)).symm.trans (h.trans (congrArg colour (eqMark q)))
  · intro i j
    exact FreeExtension.allowed_overlap_lift Q.chart kept hQo hQc i j
  · intro S hne hc
    let T := (Set.toFinite S).toFinset
    have hT : (T : Set F.Points) = S := (Set.toFinite S).coe_toFinset
    have hTc : (chartGraph F.chart).IsClique (T : Set F.Points) := hT.symm ▸ hc
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, ?_⟩
      change x ∈ (T : Set F.Points)
      rwa [hT]
    obtain ⟨j, hj⟩ := FreeExtension.conformal_lift Q.chart kept
      (fun S hne hcli => hQconf S (by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx⟩) hcli)
      T hTne hTc
    exact ⟨j, hT ▸ hj⟩
  · intro n _ c hc
    obtain ⟨d, hd⟩ := FreeExtension.short_cycle_restricts Q.chart kept hc.1 c hc.2
    exact hacyclic (d.trans (Function.Embedding.subtype _)) ⟨hc.1, hd⟩ (fun i => (d i).property)

end RamseyGroups.ProjectedPicture
