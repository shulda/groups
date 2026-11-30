module

public import Groups.Acyclic.Contractions
public import Mathlib.Algebra.BigOperators.Group.List.Defs

@[expose] public section

/-!
# Acyclic cosets and products along cyclic words

A sequence of intersecting cosets has a choice of boundary points. The
group differences between successive boundary points multiply to one.
Membership of a difference in the two adjacent intersection subgroups
produces a common point of the corresponding consecutive triple.
-/

namespace RamseyGroups

open scoped Pointwise

universe u v

private theorem telescoping_path {G : Type u} [Group G] (n : ℕ)
    (b : Fin (n + 1) → G) :
    (List.ofFn fun i : Fin n => (b i.castSucc)⁻¹ * b i.succ).prod =
      (b 0)⁻¹ * b (Fin.last n) := by
  induction n with
  | zero =>
    have e : Fin.last 0 = (0 : Fin 1) := rfl
    simp [e]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have htail :=
      ih (fun i => b i.succ)
    change (List.ofFn fun i : Fin n => (b i.castSucc.succ)⁻¹ * b i.succ.succ).prod =
      (b (0 : Fin (n + 1)).succ)⁻¹ * b (Fin.last n).succ at htail
    rw [Fin.succ_last] at htail
    have hlast (i : Fin n) : i.succ.castSucc = i.castSucc.succ := rfl
    simp only [hlast, Fin.castSucc_zero, htail, mul_assoc, mul_inv_cancel_left]

private theorem telescoping_cycle {G : Type u} [Group G] (n : ℕ) [NeZero n]
    (b : Fin n → G) :
    (List.ofFn fun i => (b i)⁻¹ * b (i + 1)).prod = 1 := by
  let extended (i : Fin (n + 1)) := if hi : i.val < n then b ⟨i.val, hi⟩ else b 0
  have hedge (i : Fin n) : extended i.castSucc = b i := by
    simp [extended, i.isLt]
  have hnext (i : Fin n) : extended i.succ = b (i + 1) := by
    unfold extended
    by_cases h : i.val + 1 < n
    · have heq : (⟨i.val + 1, h⟩ : Fin n) = i + 1 := by
        apply Fin.ext
        change i.val + 1 = (i.val + 1 % n) % n
        rw [Nat.add_mod_mod, Nat.mod_eq_of_lt h]
      simpa only [Fin.val_succ, dite_eq_left h] using congrArg b heq
    · have hn : i.val + 1 = n := by omega
      have heq : i + 1 = 0 := by
        apply Fin.ext
        change (i.val + 1 % n) % n = 0
        rw [Nat.add_mod_mod, hn, Nat.mod_self]
      simp only [Fin.val_succ, dite_eq_right h, heq]
  have hzero : extended 0 = b 0 := by
    simp [extended, NeZero.pos n]
  have hlast : extended (Fin.last n) = b 0 := by simp [extended]
  have h := telescoping_path n extended
  simpa only [hedge, hnext, hzero, hlast, inv_mul_cancel] using h

/-- The finite cyclic word condition needed to prove coset contractions. -/
def ContractsTrivialWords {I : Type u} {G : Type v} [Group G]
    (K : Set I → Subgroup G) (d : ℕ) : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → n ≤ d → ∀ (D : Fin n → Set I) (a : Fin n → G),
    (∀ i, a i ∈ K (D i)) → (List.ofFn a).prod = 1 →
    ∃ i, a (i + 1) ∈ (K (D i ∩ D (i + 1)) : Set G) *
      (K (D (i + 1) ∩ D (i + 1 + 1)) : Set G)

theorem hasCosetContractions_of_contractsTrivialWords {I : Type u} {G : Type v} [Group G]
    {K : Set I → Subgroup G} {d : ℕ}
    (hinter : ∀ D E, K D ⊓ K E = K (D ∩ E))
    (hwords : ContractsTrivialWords K d) :
    HasCosetContractions (subgroupCosets K) d := by
  intro n inst hn hd C hc hnear
  classical
  choose D anchor hanchor using hc
  choose mark hmark hmark' using hnear
  let b (i : Fin n) := mark (i - 1)
  have hb (i : Fin n) : b i ∈ C i := by simpa [b] using hmark' (i - 1)
  have hb' (i : Fin n) : b (i + 1) ∈ C i := by simpa [b] using hmark i
  have hh (i : Fin n) : C i = b i • (K (D i) : Set G) := by
    rw [hanchor]
    exact (leftCoset_eq_iff (K (D i))).2
      ((mem_leftCoset_iff (anchor i)).1 (hanchor i ▸ hb i))
  let a (i : Fin n) := (b i)⁻¹ * b (i + 1)
  have ha (i : Fin n) : a i ∈ K (D i) :=
    (mem_leftCoset_iff (b i)).1 (hh i ▸ hb' i)
  obtain ⟨i, hi⟩ := hwords n hn hd D a ha (telescoping_cycle n b)
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hi
  have hu' : u ∈ K (D i) ⊓ K (D (i + 1)) :=
    (hinter _ _).symm ▸ (show u ∈ K (D i ∩ D (i + 1)) from hu)
  have hv' : v ∈ K (D (i + 1)) ⊓ K (D (i + 1 + 1)) :=
    (hinter _ _).symm ▸ (show v ∈ K (D (i + 1) ∩ D (i + 1 + 1)) from hv)
  let x := b (i + 1) * u
  have hx : x = b (i + 1 + 1) * v⁻¹ := by
    dsimp [x]
    have h : b (i + 1) * u * v = b (i + 1 + 1) := by
      rw [mul_assoc, huv]
      simp [a]
    rw [← h, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨i, x, ?_, ?_, ?_⟩
  · rw [hh]
    have hh' : b i • (K (D i) : Set G) = b (i + 1) • (K (D i) : Set G) :=
      (leftCoset_eq_iff (K (D i))).2 (ha i)
    rw [hh']
    exact mem_leftCoset _ hu'.1
  · rw [hh]
    exact mem_leftCoset _ hu'.2
  · rw [hh, hx]
    exact mem_leftCoset _ ((K _).inv_mem hv'.2)

end RamseyGroups
