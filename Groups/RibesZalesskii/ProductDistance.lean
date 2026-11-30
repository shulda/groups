module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fin.SuccPred

public section

/-!
# A metric obstruction to subgroup product membership

In an isometric group action, if a sequence of points has consecutive
distances at most one, products of their respective stabilizers move the
last point within the length of the sequence from the first point.
-/

namespace RamseyGroups

universe u v

variable {G : Type u} [Group G] {X : Type v}

theorem distance_prod_le_of_fixes (ρ : G →* Equiv.Perm X) (d : X → X → ℕ)
    (hself : ∀ x, d x x = 0)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (hiso : ∀ a x y, d (ρ a x) (ρ a y) = d x y)
    (n : ℕ) (a : Fin (n + 1) → G) (p : Fin (n + 1) → X)
    (hfix : ∀ i, ρ (a i) (p i) = p i)
    (hnear : ∀ i : Fin n, d (p i.castSucc) (p i.succ) ≤ 1) :
    d (p 0) (ρ (List.ofFn a).prod (p (Fin.last n))) ≤ n := by
  induction n with
  | zero =>
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    simp [hlast, hfix 0, hself]
  | succ n ih =>
    let v := p (0 : Fin (n + 1)).succ
    let b : G := (List.ofFn fun i : Fin (n + 1) => a i.succ).prod
    let w := ρ b (p (Fin.last (n + 1)))
    have htail : d v w ≤ n :=
      ih (fun i => a i.succ) (fun i => p i.succ) (fun i => hfix i.succ)
        (fun i => hnear i.succ)
    have hfirst : d (p 0) (ρ (a 0) v) ≤ 1 := by
      calc
        d (p 0) (ρ (a 0) v) = d (ρ (a 0) (p 0)) (ρ (a 0) v) :=
          congrArg (fun x => d x (ρ (a 0) v)) (hfix 0).symm
        _ = d (p 0) v := hiso (a 0) (p 0) v
        _ ≤ 1 := hnear 0
    have hrest : d (ρ (a 0) v) (ρ (a 0) w) ≤ n := by
      rw [hiso]
      exact htail
    calc
      d (p 0) (ρ (List.ofFn a).prod (p (Fin.last (n + 1)))) = d (p 0) (ρ (a 0) w) := by
        rw [List.ofFn_succ, List.prod_cons, map_mul, Equiv.Perm.mul_apply]
      _ ≤ d (p 0) (ρ (a 0) v) + d (ρ (a 0) v) (ρ (a 0) w) :=
        htriangle _ _ _
      _ ≤ n + 1 := by simpa only [Nat.add_comm 1 n] using Nat.add_le_add hfirst hrest

/-- A point at distance greater than the number of steps detects the
non-membership of a permutation in the product of the given stabilizers. -/
theorem separates_product_of_distance (ρ : G →* Equiv.Perm X) (d : X → X → ℕ)
    (hself : ∀ x, d x x = 0)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (hiso : ∀ a x y, d (ρ a x) (ρ a y) = d x y)
    (n : ℕ) (H : Fin (n + 1) → Subgroup G) (p : Fin (n + 1) → X)
    (hfix : ∀ (i) (a : H i), ρ a.1 (p i) = p i)
    (hnear : ∀ i : Fin n, d (p i.castSucc) (p i.succ) ≤ 1)
    (g : G) (hfar : n < d (p 0) (ρ g (p (Fin.last n)))) :
    ¬ ∃ a : (i : Fin (n + 1)) → H i, ρ g = ρ (List.ofFn fun i => (a i).1).prod := by
  rintro ⟨a, ha⟩
  apply (Nat.not_le_of_lt hfar)
  rw [ha]
  exact distance_prod_le_of_fixes ρ d hself htriangle hiso n (fun i => (a i).1) p
    (fun i => hfix i (a i)) hnear

end RamseyGroups
