module

public import Groups.CosetCycles
public import Groups.OverlapClosure
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace RamseyGroups

universe u v w z

/-- Two distinct vertices are adjacent when they occur in a common chart. -/
def chartGraph {J : Type u} {B : Type v} {X : Type w} (chart : J → B ↪ X) :
    SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ j, x ∈ Set.range (chart j) ∧ y ∈ Set.range (chart j)
  symm := ⟨by
    rintro x y ⟨hne, j, hx, hy⟩
    exact ⟨hne.symm, j, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace FreeExtension

variable {J : Type u} {B : Type v} {X : Type w}
variable (chart : J → B ↪ X) (Q : Set X)

/-- Keep points of the closed subset and replace every remaining point by a
separate fresh vertex for each chart containing it. -/
abbrev Point :=
  Q ⊕ (Σ j : J, {b : B // chart j b ∉ Q})

def old : Q ↪ Point chart Q :=
  ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

def forget : Point chart Q → X
  | .inl x => x.val
  | .inr ⟨j, b⟩ => chart j b.val

@[simp]
theorem forget_old (x : Q) : forget chart Q (old chart Q x) = x.val := rfl

noncomputable def lift (j : J) (b : B) : Point chart Q := by
  classical
  exact if h : chart j b ∈ Q then .inl ⟨chart j b, h⟩ else .inr ⟨j, ⟨b, h⟩⟩

@[simp]
theorem forget_lift (j : J) (b : B) :
    forget chart Q (lift chart Q j b) = chart j b := by
  classical
  by_cases h : chart j b ∈ Q <;> simp [lift, forget, h]

noncomputable def chartLift (j : J) : B ↪ Point chart Q :=
  ⟨lift chart Q j, fun b b' h => (chart j).injective (by
    simpa only [forget_lift] using congrArg (forget chart Q) h)⟩

@[simp]
theorem forget_chartLift (j : J) (b : B) :
    forget chart Q (chartLift chart Q j b) = chart j b := forget_lift chart Q j b

theorem chartLift_eq_old {j : J} {b : B} (h : chart j b ∈ Q) :
    chartLift chart Q j b = old chart Q ⟨chart j b, h⟩ := by
  classical
  change lift chart Q j b = Sum.inl _
  unfold lift
  rw [dite_eq_left h]

theorem fresh_unique_chart {j : J} {b : {b : B // chart j b ∉ Q}} {k : J} :
    (Sum.inr ⟨j, b⟩ : Point chart Q) ∈ Set.range (chartLift chart Q k) → k = j := by
  classical
  rintro ⟨c, hc⟩
  change lift chart Q k c = Sum.inr _ at hc
  by_cases hm : chart k c ∈ Q
  · simp [lift, hm] at hc
  · unfold lift at hc
    rw [dite_eq_right hm] at hc
    exact congrArg Sigma.fst (Sum.inr.inj hc)

theorem old_mem_chart_iff {j : J} {x : Q} :
    old chart Q x ∈ Set.range (chartLift chart Q j) ↔ x.val ∈ Set.range (chart j) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hh := congrArg (forget chart Q) hb
    simpa only [forget_chartLift, forget_old] using hh
  · rintro ⟨b, hb⟩
    have hm : chart j b ∈ Q := hb.symm ▸ x.property
    exact ⟨b, (chartLift_eq_old chart Q hm).trans (congrArg (old chart Q) (Subtype.ext hb))⟩

theorem chartGraph_adj_old_iff {x y : Q} :
    (chartGraph (chartLift chart Q)).Adj (old chart Q x) (old chart Q y) ↔
      (chartGraph chart).Adj x.val y.val := by
  constructor
  · rintro ⟨hne, j, hx, hy⟩
    exact ⟨fun h => hne (congrArg (old chart Q) (Subtype.ext h)), j,
      (old_mem_chart_iff chart Q).1 hx, (old_mem_chart_iff chart Q).1 hy⟩
  · rintro ⟨hne, j, hx, hy⟩
    exact ⟨fun h => hne (congrArg Subtype.val ((old chart Q).injective h)), j,
      (old_mem_chart_iff chart Q).2 hx, (old_mem_chart_iff chart Q).2 hy⟩

theorem chartLift_overlap_eq_of_ne {j k : J} (hne : j ≠ k) {a b : B} :
    chartLift chart Q j a = chartLift chart Q k b ↔
      chart j a ∈ Q ∧ chart j a = chart k b := by
  classical
  constructor
  · intro h
    have he : chart j a = chart k b := by
      simpa only [forget_chartLift] using congrArg (forget chart Q) h
    refine ⟨?_, he⟩
    by_contra hfresh
    have heq : chartLift chart Q j a = Sum.inr ⟨j, ⟨a, hfresh⟩⟩ := by
      change lift chart Q j a = _
      unfold lift
      rw [dite_eq_right hfresh]
    exact hne ((fresh_unique_chart chart Q ⟨b, h.symm.trans heq⟩).symm)
  · rintro ⟨ha, he⟩
    have hb : chart k b ∈ Q := he ▸ ha
    rw [chartLift_eq_old chart Q ha, chartLift_eq_old chart Q hb]
    exact congrArg (old chart Q) (Subtype.ext he)

/-- Replacing all points outside a closed set by chart-specific fresh points
preserves allowed overlaps exactly. -/
theorem allowed_overlap_lift {A : Type z} {marks : Set (A ↪ B)}
    (hoverlap : ∀ j k, AllowedOverlap marks (fun a b => chart j a = chart k b))
    (hclosed : ∀ j, AllowedOverlap.IsAllowedDomain marks (chart j ⁻¹' Q)) (j k : J) :
    AllowedOverlap marks (fun a b => chartLift chart Q j a = chartLift chart Q k b) := by
  classical
  by_cases he : j = k
  · subst k
    have heq : (fun a b => chartLift chart Q j a = chartLift chart Q j b) =
        (fun a b => a = b) := by
      funext a b
      exact propext (chartLift chart Q j).injective.eq_iff
    rw [heq]
    exact AllowedOverlap.identity
  · have heq : (fun a b => chartLift chart Q j a = chartLift chart Q k b) =
        (fun a b => chart j a ∈ Q ∧ chart j a = chart k b) := by
      funext a b
      exact propext (chartLift_overlap_eq_of_ne chart Q he)
    rw [heq]
    exact (hoverlap j k).restrict_left (hclosed j)

/-- Any neighbour of a fresh vertex lies in its unique chart. -/
theorem neighbour_of_fresh {j : J} {b : {b : B // chart j b ∉ Q}} {z : Point chart Q}
    (h : (chartGraph (chartLift chart Q)).Adj (.inr ⟨j, b⟩) z) :
    z ∈ Set.range (chartLift chart Q j) := by
  obtain ⟨_, k, hx, hz⟩ := h
  exact fresh_unique_chart chart Q hx ▸ hz

/-- A fresh point is simplicial, since its neighbours share its chart. -/
theorem fresh_neighbours_adjacent {j : J} {b : {b : B // chart j b ∉ Q}}
    {x y : Point chart Q} (hne : x ≠ y)
    (hx : (chartGraph (chartLift chart Q)).Adj (.inr ⟨j, b⟩) x)
    (hy : (chartGraph (chartLift chart Q)).Adj (.inr ⟨j, b⟩) y) :
    (chartGraph (chartLift chart Q)).Adj x y :=
  ⟨hne, j, neighbour_of_fresh chart Q hx, neighbour_of_fresh chart Q hy⟩

private theorem four_neighbour_ne : ∀ j : Fin 4, j - 1 ≠ j + 1 := by decide

private theorem five_neighbour_ne : ∀ j : Fin 5, j - 1 ≠ j + 1 := by decide

private theorem four_neighbour_nonadj : ∀ j : Fin 4, ¬ CyclicAdjacent (j - 1) (j + 1) := by
  decide

private theorem five_neighbour_nonadj : ∀ j : Fin 5, ¬ CyclicAdjacent (j - 1) (j + 1) := by
  decide

/-- A short induced cycle in the free extension uses only old vertices. -/
theorem short_cycle_uses_old {n : Nat} [NeZero n] (hn : n = 4 ∨ n = 5)
    (cycle : Fin n ↪ Point chart Q)
    (hcycle : ∀ i j, (chartGraph (chartLift chart Q)).Adj (cycle i) (cycle j) ↔ CyclicAdjacent i j) :
    ∀ i, ∃ x : Q, cycle i = old chart Q x := by
  have hdistinct (i : Fin n) : i - 1 ≠ i + 1 := by
    rcases hn with rfl | rfl
    · exact four_neighbour_ne i
    · exact five_neighbour_ne i
  have hnonadj (i : Fin n) : ¬ CyclicAdjacent (i - 1) (i + 1) := by
    rcases hn with rfl | rfl
    · exact four_neighbour_nonadj i
    · exact five_neighbour_nonadj i
  intro i
  cases h : cycle i with
  | inl x => exact ⟨x, rfl⟩
  | inr jb =>
      exfalso
      have hprev : (chartGraph (chartLift chart Q)).Adj (cycle i) (cycle (i - 1)) :=
        (hcycle _ _).2 (Or.inr (by simp))
      have hnext : (chartGraph (chartLift chart Q)).Adj (cycle i) (cycle (i + 1)) :=
        (hcycle _ _).2 (Or.inl rfl)
      rw [h] at hprev hnext
      have hchord := fresh_neighbours_adjacent chart Q
        (fun e => hdistinct i (cycle.injective e)) hprev hnext
      exact hnonadj i ((hcycle _ _).1 hchord)

/-- An induced short cycle in the free extension gives an induced short cycle
in the original graph restricted to the kept subset. -/
theorem short_cycle_restricts {n : Nat} [NeZero n] (hn : n = 4 ∨ n = 5)
    (cycle : Fin n ↪ Point chart Q)
    (hcycle : ∀ i j, (chartGraph (chartLift chart Q)).Adj (cycle i) (cycle j) ↔ CyclicAdjacent i j) :
    ∃ c : Fin n ↪ Q, ∀ i j, (chartGraph chart).Adj (c i).val (c j).val ↔ CyclicAdjacent i j := by
  classical
  choose kept hk using short_cycle_uses_old chart Q hn cycle hcycle
  let c : Fin n ↪ Q := ⟨kept, fun i j he =>
    cycle.injective ((hk i).trans ((congrArg (old chart Q) he).trans (hk j).symm))⟩
  refine ⟨c, fun i j => ?_⟩
  change (chartGraph chart).Adj (kept i).val (kept j).val ↔ CyclicAdjacent i j
  simpa only [hk i, hk j, chartGraph_adj_old_iff] using hcycle i j

/-- Conformality survives free extension. A clique meeting a fresh point lies
in one chart, and an entirely old clique can be covered in the original graph. -/
theorem conformal_lift
    (hbase : ∀ T : Finset X, T.Nonempty → (chartGraph chart).IsClique (T : Set X) →
      ∃ j, (T : Set X) ⊆ Set.range (chart j))
    (S : Finset (Point chart Q)) (hne : S.Nonempty)
    (hclique : (chartGraph (chartLift chart Q)).IsClique (S : Set (Point chart Q))) :
    ∃ j, (S : Set (Point chart Q)) ⊆ Set.range (chartLift chart Q j) := by
  classical
  by_cases hfresh : ∃ (j : J) (b : {b : B // chart j b ∉ Q}), Sum.inr ⟨j, b⟩ ∈ S
  · obtain ⟨j, b, hm⟩ := hfresh
    refine ⟨j, ?_⟩
    intro x hx
    by_cases he : x = Sum.inr ⟨j, b⟩
    · subst x
      refine ⟨b.val, ?_⟩
      change lift chart Q j b.val = _
      unfold lift
      rw [dite_eq_right b.property]
    · exact neighbour_of_fresh chart Q (hclique hm hx (Ne.symm he))
  · have old_of_mem {x : Point chart Q} (hx : x ∈ S) : ∃ p : Q, x = old chart Q p := by
      cases x with
      | inl p => exact ⟨p, rfl⟩
      | inr jb => exact (hfresh ⟨jb.1, jb.2, hx⟩).elim
    have hc : (chartGraph chart).IsClique (S.image (forget chart Q) : Set X) := by
      intro a ha b hb hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨px, rfl⟩ := old_of_mem hx
      obtain ⟨py, rfl⟩ := old_of_mem hy
      exact (chartGraph_adj_old_iff chart Q).1
        (hclique hx hy (fun he => hn (congrArg (forget chart Q) he)))
    obtain ⟨j, hj⟩ := hbase (S.image (forget chart Q)) (hne.image _) hc
    refine ⟨j, fun x hx => ?_⟩
    obtain ⟨p, rfl⟩ := old_of_mem hx
    exact (old_mem_chart_iff chart Q).2 (hj (Finset.mem_image_of_mem (forget chart Q) hx))

/-- The selected charts contained in the kept subset retain all their vertices. -/
def keptChart (j : J) (hj : ∀ b, chart j b ∈ Q) : B ↪ Q :=
  ⟨fun b => ⟨chart j b, hj b⟩, fun _ _ he => (chart j).injective (congrArg Subtype.val he)⟩

theorem chartLift_of_contained (j : J) (hj : ∀ b, chart j b ∈ Q) (b : B) :
    chartLift chart Q j b = old chart Q (keptChart chart Q j hj b) :=
  chartLift_eq_old chart Q (hj b)

end FreeExtension
end RamseyGroups
