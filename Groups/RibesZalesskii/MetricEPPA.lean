module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Embedding.Basic

@[expose] public section

/-!
# Bounded integer metrics and EPPA

The hypothesis used in the reduction from bounded integer metric EPPA
to subgroup product separation.
-/

namespace RamseyGroups

universe u

/-- An integer-valued metric whose diameter is at most `D`. -/
structure BoundedNatMetric (D : ℕ) (X : Type u) where
  dist : X → X → ℕ
  dist_self : ∀ x, dist x x = 0
  eq_of_dist_eq_zero : ∀ {x y}, dist x y = 0 → x = y
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  dist_le : ∀ x y, dist x y ≤ D

/-- Every finite metric with distances in `{0, …, D}` has a finite
isometric extension witnessing EPPA at the same diameter bound. -/
def FiniteBoundedMetricsHaveEPPA (D : ℕ) : Prop :=
  ∀ {X : Type u} [Finite X] (A : BoundedNatMetric D X),
    ∃ (Y : Type u) (_ : Finite Y) (B : BoundedNatMetric D Y) (f : X ↪ Y),
      (∀ x y, B.dist (f x) (f y) = A.dist x y) ∧
      ∀ (U V : Set X) (p : U ≃ V),
        (∀ x y : U, A.dist x.1 y.1 = A.dist (p x).1 (p y).1) →
        ∃ g : Equiv.Perm Y,
          (∀ x y, B.dist (g x) (g y) = B.dist x y) ∧
          ∀ x : U, g (f x.1) = f (p x).1

end RamseyGroups
