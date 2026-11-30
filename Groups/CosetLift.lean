module

public import Groups.CosetCycles
public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

namespace RamseyGroups

open scoped Pointwise

universe u v w

/-- A point of a full coset lift consists of its base vertex and the coset of
positions at which it occurs. -/
@[ext]
structure CosetPoint {X : Type v} {G : Type u} [Group G] (H : X → Subgroup G) where
  vertex : X
  positions : Set G
  isCoset : ∃ a : G, positions = a • (H vertex : Set G)

namespace CosetPoint

variable {X : Type v} {G : Type u} [Group G] {H : X → Subgroup G}

/-- The lift of a vertex in a specified position. -/
def ofPosition (x : X) (g : G) : CosetPoint H :=
  ⟨x, g • (H x : Set G), ⟨g, rfl⟩⟩

theorem mem_at (x : X) (g : G) : g ∈ (ofPosition (H := H) x g).positions :=
  mem_own_leftCoset (H x).toSubmonoid g

/-- Every position of a coset can serve as its representative. -/
theorem positions_eq_of_mem (z : CosetPoint H) {g : G} (hg : g ∈ z.positions) :
    z.positions = g • (H z.vertex : Set G) := by
  obtain ⟨a, ha⟩ := z.isCoset
  rw [ha] at hg ⊢
  exact (leftCoset_eq_iff (H z.vertex)).2 ((mem_leftCoset_iff a).1 hg)

theorem eq_at_of_mem (z : CosetPoint H) {g : G} (hg : g ∈ z.positions) :
    z = ofPosition z.vertex g := by
  exact CosetPoint.ext rfl (z.positions_eq_of_mem hg)

/-- The full coset lift retains each base edge at every common position
of its two endpoints. -/
def graph (base : SimpleGraph X) : SimpleGraph (CosetPoint H) where
  Adj x y := base.Adj x.vertex y.vertex ∧ (x.positions ∩ y.positions).Nonempty
  symm := ⟨by
    rintro x y ⟨h, g, hx, hy⟩
    exact ⟨h.symm, g, hy, hx⟩⟩
  loopless := ⟨fun _ h => base.irrefl h.1⟩

theorem graph_adj_at_iff {base : SimpleGraph X} {x y : X} {g : G} :
    (graph (H := H) base).Adj (ofPosition x g) (ofPosition y g) ↔ base.Adj x y := by
  constructor
  · exact And.left
  · intro h
    exact ⟨h, g, mem_at x g, mem_at y g⟩

/-- For distinct nonadjacent base vertices, the generating subgroups meet
trivially. In particular two distinct nonadjacent lifted vertices can share
at most a single position. -/
theorem graphProjection (base : SimpleGraph X)
    (hthin : ∀ ⦃x y : X⦄, x ≠ y → ¬ base.Adj x y → H x ⊓ H y = ⊥) :
    CosetGraphProjection (graph (H := H) base) base
      CosetPoint.vertex CosetPoint.positions := by
  have injAt (g : G) : Set.InjOn (vertex : CosetPoint H → X)
      {z | g ∈ z.positions} := by
    intro x hx y hy he
    rw [x.eq_at_of_mem hx, y.eq_at_of_mem hy, he]
  refine ⟨?_, injAt, ?_, ?_, ?_⟩
  · intro x y h
    exact h.2
  · intro x y h
    exact h.1
  · intro g x y hx hy ha
    exact ⟨ha, g, hx, hy⟩
  · intro x y hne hna g hg k hk
    have hneBase : x.vertex ≠ y.vertex := fun he => hne (injAt g hg.1 hg.2 he)
    have hnaBase : ¬ base.Adj x.vertex y.vertex := fun ha => hna ⟨ha, g, hg⟩
    have hx : g⁻¹ * k ∈ H x.vertex := (mem_leftCoset_iff g).1
      (by simpa only [← x.positions_eq_of_mem hg.1] using hk.1)
    have hy : g⁻¹ * k ∈ H y.vertex := (mem_leftCoset_iff g).1
      (by simpa only [← y.positions_eq_of_mem hg.2] using hk.2)
    have hboth : g⁻¹ * k ∈ H x.vertex ⊓ H y.vertex := ⟨hx, hy⟩
    rw [hthin hneBase hnaBase, Subgroup.mem_bot] at hboth
    exact inv_mul_eq_one.mp hboth

/-- The subgroup-intersection condition follows from the support lattice law.
A mark containing distinct vertices supplies a base edge between them. -/
theorem thin_of_support {I : Type w} (base : SimpleGraph X) (support : X → Set I)
    (groupOn : Set I → Subgroup G)
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    (hempty : groupOn ∅ = ⊥)
    (hsupported : ∀ ⦃x y i⦄, x ≠ y → i ∈ support x → i ∈ support y → base.Adj x y)
    {x y : X} (hne : x ≠ y) (hna : ¬ base.Adj x y) :
    groupOn (support x) ⊓ groupOn (support y) = ⊥ := by
  have h : support x ∩ support y = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    exact fun i hi => hna (hsupported hne hi.1 hi.2)
  rw [hinter, h, hempty]

/-- Localization for the full coset picture defined by a family of supports. -/
theorem localize_of_support {I : Type w} (base : SimpleGraph X) (support : X → Set I)
    (groupOn : Set I → Subgroup G)
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    (hempty : groupOn ∅ = ⊥)
    (hsupported : ∀ ⦃x y i⦄, x ≠ y → i ∈ support x → i ∈ support y → base.Adj x y)
    {d n : Nat} [NeZero n] (hn : n = 4 ∨ n = 5) (hnd : n ≤ d)
    (hF : HasCosetContractions {S : Set G | ∃ (D : Set I) (g : G), S = g • (groupOn D : Set G)} d)
    (cycle : Fin n ↪ CosetPoint (groupOn ∘ support))
    (induced : ∀ i j, (graph base).Adj (cycle i) (cycle j) ↔ CyclicAdjacent i j) :
    ∃ g, (∀ i, g ∈ (cycle i).positions) ∧ Function.Injective (vertex ∘ cycle) ∧
      ∀ i j, base.Adj (cycle i).vertex (cycle j).vertex ↔ CyclicAdjacent i j := by
  refine localize_short_coset_cycle
    (graphProjection base (by
      intro x y hne hna
      exact thin_of_support base support groupOn hinter hempty hsupported hne hna))
    hF ?_ hn hnd cycle induced
  intro z
  obtain ⟨g, hg⟩ := z.isCoset
  exact ⟨support z.vertex, g, hg⟩

end CosetPoint

end RamseyGroups
