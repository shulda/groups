module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fin.Basic

public section

/-!
# Iterating finite-family colour synchronization

The one-mark step preserves all tracked lifts under a chosen homomorphism
and makes the images of one marked subgroup receive a common colour.
Pulling the colouring back through the later stages lets the choices run
backwards, making every processed mark monochromatic at once.
-/

namespace RamseyGroups
namespace Transfer

variable {D I : Type} [Group D] (table : I → Subgroup D)

structure Stage where
  Host : Type
  [group : Group Host]
  [finite : Finite Host]
  lifts : ∀ i, Set (table i →* Host)
  inhabited : ∀ i, (lifts i).Nonempty

attribute [instance] Stage.group Stage.finite

namespace Stage

variable {table}

@[expose] def Transports (A B : Stage table) (f : A.Host →* B.Host) : Prop :=
  ∀ i e, e ∈ A.lifts i → f.comp e ∈ B.lifts i

@[expose] def ConstantOnLifts (A B : Stage table) (r : ℕ) (H : Subgroup D)
    (f : A.Host →* B.Host) (colour : Set B.Host → Fin r) : Prop :=
  ∃ c : Fin r, ∀ i (h : H ≤ table i) (e : table i →* A.Host), e ∈ A.lifts i →
    colour (Set.range ((f.comp e).comp (Subgroup.inclusion h))) = c

/-- A stage focuses one marked subgroup after seeing the colouring. -/
@[expose] def Focuses (A B : Stage table) (r : ℕ) (H : Subgroup D) : Prop :=
  ∀ colour : Set B.Host → Fin r, ∃ f : A.Host →* B.Host,
    A.Transports B f ∧ A.ConstantOnLifts B r H f colour

inductive Chain (r : ℕ) : Stage table → List (Subgroup D) → Stage table → Prop
  | nil (A : Stage table) : Chain r A [] A
  | cons {A B C : Stage table} {H : Subgroup D} {marks : List (Subgroup D)} :
      A.Focuses B r H → Chain r B marks C → Chain r A (H :: marks) C

private theorem range_comp_eq_image {A B C : Type} [Group A] [Group B] [Group C]
    (k : B →* C) (f : A →* B) :
    Set.range (k.comp f) = k '' Set.range f := by
  change Set.range (k ∘ f) = k '' Set.range f
  exact Set.range_comp _ _

/-- Every processed mark is synchronized on a transported set of lifts. -/
theorem Chain.pick {r : ℕ} {A B : Stage table} {marks : List (Subgroup D)}
    (chain : Chain r A marks B) (colour : Set B.Host → Fin r) :
    ∃ f : A.Host →* B.Host, A.Transports B f ∧
      ∀ H ∈ marks, A.ConstantOnLifts B r H f colour := by
  induction chain with
  | nil A =>
    exact ⟨MonoidHom.id _, fun _ _ he => he, by simp⟩
  | @cons A B C H marks step chain ih =>
    obtain ⟨k, hk, dk⟩ := ih colour
    let colour' (s : Set B.Host) := colour (k '' s)
    obtain ⟨f, hf, c, dc⟩ := step colour'
    refine ⟨k.comp f, fun i e he => hk i (f.comp e) (hf i e he), ?_⟩
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · refine ⟨c, fun i h e he => ?_⟩
      have hd := dc i h e he
      change colour (k '' Set.range ((f.comp e).comp (Subgroup.inclusion h))) = c at hd
      rw [← range_comp_eq_image] at hd
      exact hd
    · obtain ⟨v, hv⟩ := dk K hK
      refine ⟨v, fun i h e he => ?_⟩
      exact hv i h (f.comp e) (hf i e he)

/-- With one factor of two of product length available per mark, one can
perform the whole chain and retain the prescribed final product length. -/
theorem exists_chain_of_halving {r : ℕ} (Good : ℕ → Stage table → Prop)
    (marks : List (Subgroup D))
    (step : ∀ H ∈ marks, ∀ A n, Good (2 * n) A →
      ∃ B, Good n B ∧ A.Focuses B r H)
    (A : Stage table) (n : ℕ)
    (hA : Good (2 ^ marks.length * n) A) :
    ∃ B, Good n B ∧ Chain r A marks B := by
  induction marks generalizing A with
  | nil =>
    exact ⟨A, by simpa using hA, .nil A⟩
  | cons H marks ih =>
    have hlen : Good (2 * (2 ^ marks.length * n)) A := by
      rw [List.length_cons, Nat.pow_succ', Nat.mul_assoc] at hA
      exact hA
    obtain ⟨B, hB, hstep⟩ := step H List.mem_cons_self A _ hlen
    obtain ⟨C, hC, hchain⟩ := ih (fun K hK => step K (List.mem_cons_of_mem _ hK)) B hB
    exact ⟨C, hC, .cons hstep hchain⟩

end Stage
end Transfer
end RamseyGroups
