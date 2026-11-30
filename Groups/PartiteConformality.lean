module

public import Groups.PartiteOwnerClosure
public import Groups.TraceCompletion

public section

namespace RamseyGroups.ProjectedPicture.PartitePower

open Combinatorics

variable {A B C I : Type} {P : ProjectedPicture B C}
  {patterns : Set (A ↪ B)} {α : A ↪ C} [Finite A] [Finite B] [Finite I]
  (p₀ : A ↪ B) (j₀ : B ↪ C) (hα : (j₀ ∘ p₀ : A → C) = α)

local notation "Q" => picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα

theorem chartOwner_eq_of_private {x : (Q).Points} {o : OwnerTag P patterns α I}
    (hx : owner p₀ x = some o) {i : (Q).Index} (hi : x ∈ Set.range ((Q).chart i)) :
    chartOwner i = o := by
  rcases owner_of_mem_ownerBlock p₀ (chart_range_sub_ownerBlock p₀ j₀ hα i hi) with hn | ho
  · rw [hx] at hn
    contradiction
  · exact Option.some.inj (ho.symm.trans hx)

theorem line_adj_reflects {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (line : Line (ActiveLetter P patterns α) I) {x y : P.Points}
    (hadj : (chartGraph (Q).chart).Adj (linePoint p₀ line x) (linePoint p₀ line y)) :
    (chartGraph P.chart).Adj x y := by
  obtain ⟨hne, i, hix, hiy⟩ := hadj
  have hxy : x ≠ y := fun h => hne (congrArg (linePoint p₀ line) h)
  by_cases ho : chartOwner i = Sum.inl line
  · rcases i with ⟨l, k⟩ | w
    · have hl : l = line := Sum.inl.inj ho
      subst l
      obtain ⟨a, ha⟩ := hix
      obtain ⟨b, hb⟩ := hiy
      exact ⟨hxy, k, ⟨a, linePoint_injective p₀ line ha⟩,
        ⟨b, linePoint_injective p₀ line hb⟩⟩
    · exact (Sum.inr_ne_inl ho).elim
  have hx : owner p₀ (linePoint p₀ line x) = none := by
    rcases owner_linePoint p₀ line x with hn | hp
    · exact hn
    · exact (ho (chartOwner_eq_of_private p₀ j₀ hα hp hix)).elim
  have hy : owner p₀ (linePoint p₀ line y) = none := by
    rcases owner_linePoint p₀ line y with hn | hp
    · exact hn
    · exact (ho (chartOwner_eq_of_private p₀ j₀ hα hp hiy)).elim
  obtain ⟨t, ht⟩ := line.proper
  have hread (z : P.Points) (hz : owner p₀ (linePoint p₀ line z) = none) :
      read p₀ t (linePoint p₀ line z) = some z := by
    cases hh : read p₀ t (linePoint p₀ line z) with
    | none => exact (((read_ne_none_iff_owner_none p₀ t _).mpr hz) hh).elim
    | some u =>
        have he := ((read_line_var p₀ ht).mp hh).2
        exact congrArg some he.symm
  obtain ⟨k, _, hcov⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t i
  obtain ⟨a, ha⟩ := hix
  obtain ⟨b, hb⟩ := hiy
  exact ⟨hxy, k, hcov a x (ha ▸ hread x hx), hcov b y (hb ▸ hread y hy)⟩

/-- The auxiliary product charts cover cliques in the common power.
A clique meeting a private point lies in its block, where the variable
coordinate reflects adjacency. -/
theorem conformal {base : Set (B ↪ C)}
    (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
    (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
    (htrace : P.TraceComplete patterns α) (hconf : P.Conformal) :
    (Q).Conformal := by
  classical
  intro S hne hclique
  by_cases hpriv : ∃ x ∈ S, ∃ o : OwnerTag P patterns α I, owner p₀ x = some o
  · obtain ⟨x, hx, o, ho⟩ := hpriv
    have block : S ⊆ ownerBlock p₀ o := by
      intro y hy
      by_cases h : y = x
      · exact h.symm ▸ mem_ownerBlock_of_private p₀ ho
      · obtain ⟨_, i, hi, hiy⟩ := hclique hx hy (fun he => h he.symm)
        exact (chartOwner_eq_of_private p₀ j₀ hα ho hi) ▸
          chart_range_sub_ownerBlock p₀ j₀ hα i hiy
    rcases o with line | word
    · let T : Set P.Points := linePoint p₀ line ⁻¹' S
      have ht : T.Nonempty := by
        obtain ⟨a, ha⟩ := block hx
        exact ⟨a, show linePoint p₀ line a ∈ S from ha.symm ▸ hx⟩
      have hc : (chartGraph P.chart).IsClique T := by
        intro a ha b hb hab
        exact line_adj_reflects p₀ j₀ hα hbase hP hp₀ hj₀ line
          (hclique ha hb (fun he => hab (linePoint_injective p₀ line he)))
      obtain ⟨j, hj⟩ := hconf T ht hc
      refine ⟨.inl (line, j), fun y hy => ?_⟩
      obtain ⟨a, ha⟩ := block hy
      obtain ⟨b, hb⟩ := hj (show linePoint p₀ line a ∈ S from ha.symm ▸ hy)
      exact ⟨b, (congrArg (linePoint p₀ line) hb).trans ha⟩
    · exact ⟨.inr word, block⟩
  · have hrow (x : (Q).Points) (hx : x ∈ S) : ∃ r : Row P α I, x = Sum.inl r := by
      rcases x with row | (l | w)
      · exact ⟨row, rfl⟩
      · exact (hpriv ⟨_, hx, _, rfl⟩).elim
      · exact (hpriv ⟨_, hx, _, rfl⟩).elim
    have coordinate (t : I) :
        ∃ w : AnyLetter P patterns α, ∀ r : Row P α I,
          Sum.inl r ∈ S → r.val.2 t ∈ Set.range w.val := by
      let T : Set P.Points := {z | ∃ r : Row P α I, Sum.inl r ∈ S ∧ r.val.2 t = z}
      obtain ⟨x, hx⟩ := hne
      obtain ⟨row, h⟩ := hrow x hx
      have hT : T.Nonempty := ⟨row.val.2 t, row, h ▸ hx, rfl⟩
      have hTc : (chartGraph P.chart).IsClique T := by
        rintro a ⟨r, hr, rfl⟩ b ⟨s, hs, rfl⟩ hne'
        have he : (Sum.inl r : (Q).Points) ≠ Sum.inl s :=
          fun he => hne' (congrArg (fun r : Row P α I => r.val.2 t) (Sum.inl.inj he))
        obtain ⟨_, i, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hclique hr hs he
        obtain ⟨k, _, hcov⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t i
        refine ⟨hne', k, hcov u _ ?_, hcov v _ ?_⟩
        · rw [hu]
          rfl
        · rw [hv]
          rfl
      have hTs : T ⊆ P.project ⁻¹' Set.range α := by
        rintro _ ⟨r, _, rfl⟩
        exact ⟨r.val.1, (r.property t).symm⟩
      obtain ⟨e, he, ⟨i, p, hp, hep⟩, hcover⟩ :=
        htrace.clique_covered hconf hT hTc hTs
      exact ⟨⟨e, he, i, trivial, p, hp, hep⟩, fun r hr => hcover ⟨r, hr, rfl⟩⟩
    choose word hw using coordinate
    refine ⟨.inr word, fun x hx => ?_⟩
    obtain ⟨r, rfl⟩ := hrow x hx
    refine ⟨p₀ r.val.1, ?_⟩
    change productPoint p₀ word (p₀ r.val.1) = .inl r
    rw [productPoint_mark]
    apply congrArg Sum.inl
    apply Subtype.ext
    refine Prod.ext (by rfl) (funext fun t => ?_)
    obtain ⟨a, ha⟩ := hw t r hx
    have hp : a = r.val.1 := α.injective
      ((congrFun (word t).property.1 a).symm.trans ((congrArg P.project ha).trans (r.property t)))
    exact hp ▸ ha

end RamseyGroups.ProjectedPicture.PartitePower
