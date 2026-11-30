module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RamseyGroups

universe u v w

/-- Cover all colourings at once by assigning one preferred class to each
position. An assignment missing a colouring has only `b - 1` choices at
each of the `n` positions. Count these assignments for every colouring. -/
theorem exists_class_assignment {P : Type u} {C : Type v} {W : Type w}
    [Fintype P] [Fintype C] [Fintype W] (preferred : P → W → C)
    (h : Fintype.card W * (Fintype.card C - 1) ^ Fintype.card P <
      (Fintype.card C) ^ Fintype.card P) :
    ∃ assign : P → C, ∀ w, ∃ p, assign p = preferred p w := by
  classical
  by_contra hn
  have bad (assign : P → C) : ∃ w, ∀ p, assign p ≠ preferred p w := by
    have H := not_exists.mp hn assign
    obtain ⟨w, hw⟩ := not_forall.mp H
    exact ⟨w, fun p hp => hw ⟨p, hp⟩⟩
  let choices (w : W) (p : P) := {c : C // c ≠ preferred p w}
  let toBad (assign : P → C) : Σ w, ∀ p, choices w p :=
    ⟨Classical.choose (bad assign), fun p => ⟨assign p, Classical.choose_spec (bad assign) p⟩⟩
  have hinj : Function.Injective toBad := by
    intro f g he
    exact congrArg (fun s : Σ w, ∀ p, choices w p => fun p => (s.2 p).val) he
  have hcard := Fintype.card_le_of_injective toBad hinj
  have hchoices (w : W) (p : P) : Fintype.card (choices w p) = Fintype.card C - 1 := by
    simp [choices]
  have hpi (w : W) : Fintype.card (∀ p, choices w p) = (Fintype.card C - 1) ^ Fintype.card P := by
    simp [Fintype.card_pi, hchoices]
  have hsig : Fintype.card (Σ w, ∀ p, choices w p) =
      Fintype.card W * (Fintype.card C - 1) ^ Fintype.card P := by
    simp [Fintype.card_sigma, hpi]
  have hlhs : Fintype.card (P → C) = (Fintype.card C) ^ Fintype.card P := by
    simp [Fintype.card_pi]
  rw [hlhs, hsig] at hcard
  exact h.not_ge hcard

private theorem linear_term_le_power (x n : Nat) :
    x ^ (n + 1) + (n + 1) * x ^ n ≤ (x + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        x ^ (n + 1 + 1) + (n + 1 + 1) * x ^ (n + 1)
          ≤ (x ^ (n + 1) + (n + 1) * x ^ n) * (x + 1) := by
            have he : (x ^ (n + 1) + (n + 1) * x ^ n) * (x + 1) =
                (x ^ (n + 1 + 1) + (n + 1 + 1) * x ^ (n + 1)) + (n + 1) * x ^ n := by
              simp only [pow_succ x]
              ring
            rw [he]
            exact Nat.le_add_right _ _
        _ ≤ (x + 1) ^ (n + 1 + 1) := by
            rw [pow_succ (x + 1) (n + 1)]
            exact Nat.mul_le_mul_right _ ih

private theorem twice_pred_pow_le (b : Nat) (hb : 0 < b) :
    2 * (b - 1) ^ b ≤ b ^ b := by
  cases b with
  | zero => cases (Nat.lt_irrefl _ hb)
  | succ b =>
      simp only [Nat.add_sub_cancel]
      have h := linear_term_le_power b b
      calc
        2 * b ^ (b + 1) = b ^ (b + 1) + b ^ (b + 1) := two_mul _
        _ ≤ b ^ (b + 1) + (b + 1) * b ^ b := by
          apply Nat.add_le_add_left
          rw [pow_succ, Nat.mul_comm (b ^ b)]
          exact Nat.mul_le_mul_right _ (Nat.le_succ b)
        _ ≤ (b + 1) ^ (b + 1) := h

/-- The linear number of positions from the selection lemma is enough for the
counting inequality. Here `q ≤ 2 ^ m` bounds the number of colourings, and
`b * m < n` provides the positions. -/
theorem class_assignment_count_bound {b m n q : Nat} (hb : 0 < b)
    (hq : q ≤ 2 ^ m) (hn : b * m < n) :
    q * (b - 1) ^ n < b ^ n := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn.le
  have hpos : 0 < r := by omega
  have hpower : (2 * (b - 1) ^ b) ^ m ≤ (b ^ b) ^ m :=
    Nat.pow_le_pow_left (twice_pred_pow_le b hb) _
  have hrlt : (b - 1) ^ r < b ^ r :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  rw [hr, pow_add, pow_add, pow_mul, pow_mul]
  calc
    q * (((b - 1) ^ b) ^ m * (b - 1) ^ r)
        ≤ (2 * (b - 1) ^ b) ^ m * (b - 1) ^ r := by
      rw [mul_pow, mul_assoc]
      exact Nat.mul_le_mul_right _ hq
    _ ≤ (b ^ b) ^ m * (b - 1) ^ r := Nat.mul_le_mul_right _ hpower
    _ < (b ^ b) ^ m * b ^ r := Nat.mul_lt_mul_of_pos_left hrlt (Nat.pow_pos (Nat.pow_pos hb))

/-- If every position and colouring has a suitable class, choose one class
per position such that each colouring is served by at least one choice. -/
theorem exists_class_selection {P : Type u} {C : Type v} {W : Type w}
    [Fintype P] [Fintype C] [Fintype W] [Nonempty C] {m : Nat}
    (accepts : P → W → C → Prop)
    (hpreferred : ∀ p w, ∃ c, accepts p w c)
    (hW : Fintype.card W ≤ 2 ^ m) (hP : Fintype.card C * m < Fintype.card P) :
    ∃ assign : P → C, ∀ w, ∃ p, accepts p w (assign p) := by
  classical
  let preferred (p : P) (w : W) : C := Classical.choose (hpreferred p w)
  obtain ⟨assign, ha⟩ := exists_class_assignment preferred
    (class_assignment_count_bound Fintype.card_pos hW hP)
  refine ⟨assign, fun w => ?_⟩
  obtain ⟨p, hp⟩ := ha w
  exact ⟨p, hp.symm ▸ Classical.choose_spec (hpreferred p w)⟩

end RamseyGroups
