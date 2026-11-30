module

public import Groups.CosetLift
public import Groups.OverlapClosure
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace RamseyGroups

open scoped Pointwise

universe u v w z

namespace CosetPoint

variable {X : Type v} {G : Type u} [Group G] {H : X → Subgroup G}

theorem ofPosition_eq_iff {x y : X} {g h : G} :
    ofPosition (H := H) x g = ofPosition y h ↔ x = y ∧ g⁻¹ * h ∈ H x := by
  constructor
  · intro hxy
    have he : x = y := congrArg vertex hxy
    subst y
    exact ⟨rfl, (leftCoset_eq_iff (H x)).1 (congrArg positions hxy)⟩
  · rintro ⟨rfl, hm⟩
    exact CosetPoint.ext rfl ((leftCoset_eq_iff _).2 hm)

/-- Lift an entire chart at a single position. -/
def chartAt {B : Type w} (j : B ↪ X) (g : G) : B ↪ CosetPoint H :=
  ⟨fun x => ofPosition (j x) g, fun _ _ he => j.injective (congrArg vertex he)⟩

end CosetPoint

section Supports

variable {I : Type z} {G : Type u} [Group G]

/-- The least set of subgroup indices needed to support a given group element. -/
def leastSupport (groupOn : Set I → Subgroup G) (g : G) : Set I :=
  {i | ∀ D, g ∈ groupOn D → i ∈ D}

theorem groupOn_mono {groupOn : Set I → Subgroup G}
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E)) :
    Monotone groupOn := by
  intro D E hDE
  have he : groupOn D ⊓ groupOn E = groupOn D := by
    rw [hinter, Set.inter_eq_left.mpr hDE]
  exact he ▸ inf_le_right

/-- Finite intersections of supports still support the element. -/
theorem mem_groupOn_leastSupport [Fintype I] {groupOn : Set I → Subgroup G}
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    {g : G} (hfull : g ∈ groupOn Set.univ) :
    g ∈ groupOn (leastSupport groupOn g) := by
  classical
  have hfinite (T : Finset (Set I)) (hT : ∀ D ∈ T, g ∈ groupOn D) :
      g ∈ groupOn {i | ∀ D ∈ T, i ∈ D} := by
    induction T using Finset.induction_on with
    | empty => simpa using hfull
    | @insert D T hD ih =>
        have he : {i | ∀ E ∈ insert D T, i ∈ E} = D ∩ {i | ∀ E ∈ T, i ∈ E} := by
          ext i
          simp
        rw [he, ← hinter]
        exact ⟨hT D (Finset.mem_insert_self D T),
          ih (fun E hE => hT E (Finset.mem_insert_of_mem hE))⟩
  let T : Finset (Set I) := Finset.univ.filter (fun D => g ∈ groupOn D)
  have he : {i | ∀ D ∈ T, i ∈ D} = leastSupport groupOn g := by
    ext i
    simp [T, leastSupport]
  rw [← he]
  exact hfinite T (fun D hD => (Finset.mem_filter.mp hD).2)

/-- Membership in a subgroup is equivalent to containing the least support. -/
theorem mem_groupOn_iff_leastSupport [Fintype I] {groupOn : Set I → Subgroup G}
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    {g : G} (hfull : g ∈ groupOn Set.univ) (D : Set I) :
    g ∈ groupOn D ↔ leastSupport groupOn g ⊆ D := by
  constructor
  · intro hg i hi
    exact hi D hg
  · intro h
    exact groupOn_mono hinter h (mem_groupOn_leastSupport hinter hfull)

end Supports

/-- Full coset lifts preserve allowed chart overlaps. An overlap is the original
chart overlap restricted to the marks in the support of the position difference. -/
theorem full_coset_overlap_allowed
    {A : Type w} {B : Type v} {X I J : Type z} {G : Type u} [Group G] [Fintype I]
    {marks : Set (A ↪ B)} (charts : J → (B ↪ X)) (marked : I → Set X)
    (hmarked : ∀ i, ∃ (j : J) (p : A ↪ B), p ∈ marks ∧
      marked i = Set.range (fun a => charts j (p a)))
    (hoverlap : ∀ j k, AllowedOverlap marks (fun x y => charts j x = charts k y))
    (groupOn : Set I → Subgroup G)
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    (hfull : groupOn Set.univ = ⊤)
    (j k : J) (g h : G) :
    AllowedOverlap marks (fun x y =>
      CosetPoint.chartAt (H := fun a => groupOn {i | a ∈ marked i}) (charts j) g x =
        CosetPoint.chartAt (H := fun a => groupOn {i | a ∈ marked i}) (charts k) h y) := by
  classical
  let L : Set I := leastSupport groupOn (g⁻¹ * h)
  let T : Finset I := Finset.univ.filter (fun i => i ∈ L)
  have hdomain : AllowedOverlap.IsAllowedDomain marks {x | ∀ i ∈ L, charts j x ∈ marked i} := by
    have hs (i : I) : AllowedOverlap.IsAllowedDomain marks (charts j ⁻¹' marked i) := by
      obtain ⟨l, p, hp, himg⟩ := hmarked i
      rw [himg]
      exact AllowedOverlap.allowed_preimage_marked_range (hoverlap j l) hp
    simpa [T] using AllowedOverlap.allowed_finite_intersection T
      (fun i => charts j ⁻¹' marked i) (fun i _ => hs i)
  have hres := (hoverlap j k).restrict_left hdomain
  have he : (fun x y => CosetPoint.chartAt
        (H := fun a => groupOn {i | a ∈ marked i}) (charts j) g x =
      CosetPoint.chartAt (H := fun a => groupOn {i | a ∈ marked i}) (charts k) h y) =
      (fun x y => (∀ i ∈ L, charts j x ∈ marked i) ∧ charts j x = charts k y) := by
    funext x y
    apply propext
    change CosetPoint.ofPosition (H := fun a => groupOn {i | a ∈ marked i}) (charts j x) g =
      CosetPoint.ofPosition (charts k y) h ↔
      (∀ i ∈ L, charts j x ∈ marked i) ∧ charts j x = charts k y
    rw [CosetPoint.ofPosition_eq_iff]
    have hgh : g⁻¹ * h ∈ groupOn Set.univ := by rw [hfull]; trivial
    rw [mem_groupOn_iff_leastSupport hinter hgh, and_comm]
    rfl
  rw [he]
  exact hres

end RamseyGroups
