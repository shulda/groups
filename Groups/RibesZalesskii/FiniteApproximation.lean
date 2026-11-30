module

public import Groups.RibesZalesskii.FreeGroupAction
public import Groups.RibesZalesskii.MetricEPPA
public import Mathlib.Data.Set.Finite.Basic

public section

/-!
# Finite approximation of isometric free-group actions

Choose a finite support for the tested word paths. Apply bounded integer
metric EPPA to that support and extend the induced partial permutation of
each generator. The extended permutations freely generate the required
action on the witness space.
-/

namespace RamseyGroups

universe u v

private def restrictMetric {X : Type v} {D : ℕ} (M : BoundedNatMetric D X)
    (s : Finset X) : BoundedNatMetric D s where
  dist x y := M.dist x.1 y.1
  dist_self x := M.dist_self x.1
  eq_of_dist_eq_zero h := Subtype.ext (M.eq_of_dist_eq_zero h)
  dist_symm x y := M.dist_symm x.1 y.1
  dist_triangle x y z := M.dist_triangle x.1 y.1 z.1
  dist_le x y := M.dist_le x.1 y.1

private def partialDomain {X : Type v} (s : Finset X) (p : Equiv.Perm X) :
    Set s := {x | p x.1 ∈ s}

/-- The restriction of a permutation to transitions with both endpoints
in the finite support. Its range is the domain for the inverse. -/
private def partialRestriction {X : Type v} (s : Finset X) (p : Equiv.Perm X) :
    partialDomain s p ≃ partialDomain s p.symm where
  toFun x := ⟨⟨p x.1.1, x.2⟩, by
    change p.symm (p x.1.1) ∈ s
    simp⟩
  invFun x := ⟨⟨p.symm x.1.1, x.2⟩, by
    change p (p.symm x.1.1) ∈ s
    simp⟩
  left_inv x := Subtype.ext (Subtype.ext (p.symm_apply_apply x.1.1))
  right_inv x := Subtype.ext (Subtype.ext (p.apply_symm_apply x.1.1))

/-- Assuming EPPA at the diameter bound, every finite collection of transition
tests for a free-group isometric action is realised in a finite action. -/
theorem finite_isometric_approximation {ι : Type u} {X : Type v} {D : ℕ}
    (heppaInput : FiniteBoundedMetricsHaveEPPA.{v} D)
    (M : BoundedNatMetric D X) (σ : FreeGroup ι →* Equiv.Perm X)
    (hσ : ∀ g x y, M.dist (σ g x) (σ g y) = M.dist x y)
    (tests : Finset (FreeGroup ι × X)) :
    ∃ (s : Finset X) (Y : Type v) (_ : Finite Y)
      (N : BoundedNatMetric D Y) (f : s ↪ Y) (τ : FreeGroup ι →* Equiv.Perm Y),
      (∀ x y : s, N.dist (f x) (f y) = M.dist x.1 y.1) ∧
      (∀ g x y, N.dist (τ g x) (τ g y) = N.dist x y) ∧
      ∀ p ∈ tests, ∃ (hx : p.2 ∈ s) (hgx : σ p.1 p.2 ∈ s),
        τ p.1 (f ⟨p.2, hx⟩) = f ⟨σ p.1 p.2, hgx⟩ := by
  classical
  obtain ⟨s, hs, htest⟩ := finite_test_support.{u,v,v} σ tests
  obtain ⟨Y, hY, N, f, hf, heppa⟩ := heppaInput (restrictMetric M s)
  have hext (a : ι) :
      ∃ p : Equiv.Perm Y, (∀ x y, N.dist (p x) (p y) = N.dist x y) ∧
        ∀ x : s, ∀ hx : σ (FreeGroup.of a) x.1 ∈ s,
          p (f x) = f ⟨σ (FreeGroup.of a) x.1, hx⟩ := by
    let p := σ (FreeGroup.of a)
    let e := partialRestriction s p
    have he (x y : partialDomain s p) :
        (restrictMetric M s).dist x.1 y.1 =
          (restrictMetric M s).dist (e x).1 (e y).1 :=
      (hσ (FreeGroup.of a) x.1.1 y.1.1).symm
    obtain ⟨q, hq, hqext⟩ := heppa _ _ e he
    exact ⟨q, hq, fun x hx => hqext ⟨x, hx⟩⟩
  choose q hq hqext using hext
  let τ : FreeGroup ι →* Equiv.Perm Y := FreeGroup.lift q
  have hagree : AgreesOnGenerators σ τ s f := by
    intro a x hx
    simpa only [τ, FreeGroup.lift_apply_of] using hqext a x hx
  refine ⟨s, Y, hY, N, f, τ, hf, ?_, ?_⟩
  · intro g
    induction g with
    | one =>
      intro x y
      simp only [map_one, Equiv.Perm.one_apply]
    | of a =>
      simpa only [τ, FreeGroup.lift_apply_of] using hq a
    | inv_of a ih =>
      intro x y
      have hcancel (z : Y) : τ (FreeGroup.of a) (τ ((FreeGroup.of a)⁻¹) z) = z := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply]
      simpa only [hcancel] using (ih (τ ((FreeGroup.of a)⁻¹) x)
        (τ ((FreeGroup.of a)⁻¹) y)).symm
    | mul a b ha hb =>
      intro x y
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb]
  · intro p hp
    obtain ⟨hx, hgx⟩ := hs p hp
    exact ⟨hx, hgx, htest τ f hagree p hp hx hgx⟩

end RamseyGroups
