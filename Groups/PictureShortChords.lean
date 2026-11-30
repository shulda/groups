module

public import Groups.Ordered.SparsePicture
public import Groups.PicturePruning
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FinCases

public section

namespace RamseyGroups.ProjectedPicture

variable {B C : Type} (P : ProjectedPicture B C)

private theorem shares_of_adj {x y : P.Points} (h : (chartGraph P.chart).Adj x y) :
    SharesChart P.chart x y := by
  obtain ⟨_, j, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact ⟨j, a, b, ha, hb⟩

private theorem adj_of_shares {x y : P.Points} (hxy : x ≠ y)
    (h : SharesChart P.chart x y) : (chartGraph P.chart).Adj x y := by
  obtain ⟨j, a, b, ha, hb⟩ := h
  exact ⟨hxy, j, ⟨a, ha⟩, ⟨b, hb⟩⟩

/-- The strict chart graph is the relation of sharing a chart on distinct points. -/
theorem chartGraph_adj_iff_sharesChart {x y : P.Points} :
    (chartGraph P.chart).Adj x y ↔ x ≠ y ∧ SharesChart P.chart x y :=
  ⟨fun h => ⟨h.1, P.shares_of_adj h⟩, fun h => P.adj_of_shares h.1 h.2⟩

/-- A conformal picture covers each triangle by a single chart, including
the cases where some of its labels coincide. -/
theorem Conformal.triangle {P : ProjectedPicture B C} (h : P.Conformal) {x y z : P.Points}
    (hxy : SharesChart P.chart x y) (hyz : SharesChart P.chart y z)
    (hxz : SharesChart P.chart x z) :
    ∃ (i : P.Index) (a b c : B), P.chart i a = x ∧ P.chart i b = y ∧ P.chart i c = z := by
  let S : Set P.Points := {x, y, z}
  have hS : (chartGraph P.chart).IsClique S := by
    intro a ha b hb hab
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact (hab rfl).elim
      | exact P.adj_of_shares hab hxy
      | exact P.adj_of_shares hab hyz
      | exact P.adj_of_shares hab hxz
      | exact (P.adj_of_shares hab.symm hxy).symm
      | exact (P.adj_of_shares hab.symm hyz).symm
      | exact (P.adj_of_shares hab.symm hxz).symm
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have hz : z ∈ S := by simp [S]
  obtain ⟨i, hi⟩ := h S ⟨x, hx⟩ hS
  obtain ⟨a, ha⟩ := hi hx
  obtain ⟨b, hb⟩ := hi hy
  obtain ⟨c, hc⟩ := hi hz
  exact ⟨i, a, b, c, ha, hb, hc⟩

/-- An induced-cycle condition in terms of finite cyclic enumerations gives
the chord clauses for the relation of sharing a chart. -/
theorem shortCyclesHaveChords_of_no_shortCycle
    (h : ∀ {n : Nat} [NeZero n] (c : Fin n ↪ P.Points), ¬ P.IsShortCycle c) :
    ShortCyclesHaveChords (SharesChart P.chart) := by
  classical
  constructor
  · intro a b c d distinct ab bc cd da
    by_contra hdiag
    push Not at hdiag
    let cycle : Fin 4 ↪ P.Points := ⟨[a, b, c, d].get, distinct.injective_get⟩
    have pos (i j : Fin 4) (hne : i ≠ j) (hh : SharesChart P.chart (cycle i) (cycle j)) :
        (chartGraph P.chart).Adj (cycle i) (cycle j) :=
      P.adj_of_shares (fun he => hne (cycle.injective he)) hh
    have e01 := pos 0 1 (by decide) ab
    have e12 := pos 1 2 (by decide) bc
    have e23 := pos 2 3 (by decide) cd
    have e30 := pos 3 0 (by decide) da
    have n02 : ¬ (chartGraph P.chart).Adj (cycle 0) (cycle 2) :=
      fun he => hdiag.1 (P.shares_of_adj he)
    have n13 : ¬ (chartGraph P.chart).Adj (cycle 1) (cycle 3) :=
      fun he => hdiag.2 (P.shares_of_adj he)
    apply h cycle
    refine ⟨Or.inl rfl, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | refine iff_of_true ?_ (by decide)
        first | exact e01 | exact e12 | exact e23 | exact e30
              | exact e01.symm | exact e12.symm | exact e23.symm | exact e30.symm
      | refine iff_of_false ?_ (by decide)
        first | exact (chartGraph P.chart).irrefl
              | exact n02 | exact n13
              | exact fun he => n02 he.symm | exact fun he => n13 he.symm
  · intro a b c d e distinct ab bc cd de ea
    by_contra hdiag
    push Not at hdiag
    let cycle : Fin 5 ↪ P.Points := ⟨[a, b, c, d, e].get, distinct.injective_get⟩
    have pos (i j : Fin 5) (hne : i ≠ j) (hh : SharesChart P.chart (cycle i) (cycle j)) :
        (chartGraph P.chart).Adj (cycle i) (cycle j) :=
      P.adj_of_shares (fun he => hne (cycle.injective he)) hh
    have e01 := pos 0 1 (by decide) ab
    have e12 := pos 1 2 (by decide) bc
    have e23 := pos 2 3 (by decide) cd
    have e34 := pos 3 4 (by decide) de
    have e40 := pos 4 0 (by decide) ea
    have n02 : ¬ (chartGraph P.chart).Adj (cycle 0) (cycle 2) :=
      fun he => hdiag.1 (P.shares_of_adj he)
    have n13 : ¬ (chartGraph P.chart).Adj (cycle 1) (cycle 3) :=
      fun he => hdiag.2.1 (P.shares_of_adj he)
    have n24 : ¬ (chartGraph P.chart).Adj (cycle 2) (cycle 4) :=
      fun he => hdiag.2.2.1 (P.shares_of_adj he)
    have n30 : ¬ (chartGraph P.chart).Adj (cycle 3) (cycle 0) :=
      fun he => hdiag.2.2.2.1 (P.shares_of_adj he)
    have n41 : ¬ (chartGraph P.chart).Adj (cycle 4) (cycle 1) :=
      fun he => hdiag.2.2.2.2 (P.shares_of_adj he)
    apply h cycle
    refine ⟨Or.inr rfl, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | refine iff_of_true ?_ (by decide)
        first | exact e01 | exact e12 | exact e23 | exact e34 | exact e40
              | exact e01.symm | exact e12.symm | exact e23.symm | exact e34.symm | exact e40.symm
      | refine iff_of_false ?_ (by decide)
        first | exact (chartGraph P.chart).irrefl
              | exact n02 | exact n13 | exact n24 | exact n30 | exact n41
              | exact fun he => n02 he.symm | exact fun he => n13 he.symm | exact fun he => n24 he.symm
              | exact fun he => n30 he.symm | exact fun he => n41 he.symm

end RamseyGroups.ProjectedPicture
