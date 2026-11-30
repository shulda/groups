module

public import Groups.CosetConformality
public import Mathlib.Algebra.Group.Subgroup.Lattice

public section

/-!
# Cyclic boundary witnesses and coset contractions
-/

namespace RamseyGroups

open scoped Pointwise

universe u v

private def cycleIndex {n : ℕ} (hn : 3 ≤ n) (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (by omega)⟩

private theorem cycleIndex_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : ℕ) :
    cycleIndex hn (i + 1) = cycleIndex hn i + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  change (i + 1) % n = (i % n + (1 : Fin n).val) % n
  change (i + 1) % n = (i % n + 1 % n) % n
  exact Nat.add_mod i 1 n

/-- Coset contraction in the form where the intersections are supplied by
a cyclic family of boundary points. -/
def HasCyclicCosetTriple {I : Type u} {G : Type v} [Group G]
    (K : Set I → Subgroup G) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), n ≤ d →
    ∀ (D : Fin n → Set I) (anchor boundary : Fin n → G),
      (∀ i : ℕ, let j := cycleIndex hn i
        boundary j ∈ anchor j • (K (D j) : Set G)) →
      (∀ i : ℕ, let j := cycleIndex hn i
        boundary (cycleIndex hn (i + 1)) ∈ anchor j • (K (D j) : Set G)) →
      ∃ i < n, ∃ x : G, ∀ k < 3, let j := cycleIndex hn (i + k)
        x ∈ anchor j • (K (D j) : Set G)

theorem hasCosetContractions_of_cyclicCosetTriple {I : Type u} {G : Type v} [Group G]
    {K : Set I → Subgroup G} {d : ℕ} (h : HasCyclicCosetTriple K d) :
    HasCosetContractions (subgroupCosets K) d := by
  intro n inst hn hd C hc hnear
  classical
  choose D anchor hanchor using hc
  choose mark hmark hmark' using hnear
  let boundary (i : Fin n) := mark (i - 1)
  have hcur (i : ℕ) : boundary (cycleIndex hn i) ∈ C (cycleIndex hn i) := by
    simpa [boundary] using hmark' (cycleIndex hn i - 1)
  have hnext (i : ℕ) : boundary (cycleIndex hn (i + 1)) ∈ C (cycleIndex hn i) := by
    rw [cycleIndex_succ hn i]
    simpa [boundary] using hmark (cycleIndex hn i)
  obtain ⟨i, hi, x, hx⟩ := h n hn hd D anchor boundary
    (fun j => by
      change boundary (cycleIndex hn j) ∈ _
      rw [← hanchor (cycleIndex hn j)]
      exact hcur j)
    (fun j => by
      change boundary (cycleIndex hn (j + 1)) ∈ _
      rw [← hanchor (cycleIndex hn j)]
      exact hnext j)
  refine ⟨cycleIndex hn i, x, ?_, ?_, ?_⟩
  · rw [hanchor]
    simpa using hx 0 (by decide)
  · rw [← cycleIndex_succ hn i, hanchor]
    exact hx 1 (by decide)
  · rw [← cycleIndex_succ hn i, ← cycleIndex_succ hn (i + 1), hanchor]
    exact hx 2 (by decide)

end RamseyGroups
