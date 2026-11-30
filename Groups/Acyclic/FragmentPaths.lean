module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Find

public section

/-!
# Components along a chain with unique neighbours

If edges go from a tier to its successor and each vertex has at most one
neighbour in either direction, every vertex lies in a chain that is
closed under all neighbours.
-/

namespace RamseyGroups

universe u

variable {V : Type u} {E : V → V → Prop} {tier : V → ℕ} {bound : ℕ}

private theorem length_cons_add_tier_le
    (hstep : ∀ ⦃x y⦄, E x y → tier y = tier x + 1)
    (hbound : ∀ x, tier x < bound) {a : V} {tail : List V} (h : (a :: tail).IsChain E) :
    (a :: tail).length + tier a ≤ bound := by
  induction tail generalizing a with
  | nil =>
    have ha := hbound a
    simpa [Nat.add_comm] using Nat.succ_le_of_lt ha
  | cons b tail ih =>
    have h₁ := ih h.tail
    have h₂ := hstep h.rel
    simp only [List.length_cons] at h₁ ⊢
    omega

private theorem length_le
    (hstep : ∀ ⦃x y⦄, E x y → tier y = tier x + 1)
    (hbound : ∀ x, tier x < bound) {L : List V} (h : L.IsChain E) : L.length ≤ bound := by
  cases L with
  | nil => simp
  | cons a t => exact (Nat.le_add_right _ _).trans (length_cons_add_tier_le hstep hbound h)

/-- Every vertex belongs to a finite saturated path. A maximal path cannot
have an unlisted neighbour at either endpoint, and an interior vertex
already has both of its possible neighbours in the path. -/
theorem exists_fragmentPath
    (hstep : ∀ ⦃x y⦄, E x y → tier y = tier x + 1)
    (hbound : ∀ x, tier x < bound)
    (hright : ∀ ⦃x y z⦄, E x y → E x z → y = z)
    (hleft : ∀ ⦃x y z⦄, E x z → E y z → x = y) (x : V) :
    ∃ L : List V, x ∈ L ∧ L.IsChain E ∧
      ∀ a ∈ L, ∀ b, E a b ∨ E b a → b ∈ L := by
  classical
  let HasChain (n : ℕ) := ∃ L : List V, L.length = n ∧ x ∈ L ∧ L.IsChain E
  let M := Nat.findGreatest HasChain bound
  have h₁ : HasChain 1 := ⟨[x], rfl, by simp, List.IsChain.singleton _⟩
  have hb : 1 ≤ bound := by have hx := hbound x; omega
  obtain ⟨L, hL, hx, hc⟩ := Nat.findGreatest_spec hb h₁
  have hmax {T : List V} (hxT : x ∈ T) (hcT : T.IsChain E) : T.length ≤ L.length := by
    rw [hL]
    exact Nat.le_findGreatest (length_le hstep hbound hcT) ⟨T, rfl, hxT, hcT⟩
  refine ⟨L, hx, hc, ?_⟩
  intro a ha b hab
  rcases hab with hab | hba
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    cases post with
    | nil =>
      have hlong : ((pre ++ [a]) ++ [b]).IsChain E := hc.append
        (List.IsChain.singleton _) (by simpa using hab)
      have hh := hmax (List.mem_append_left _ hx) hlong
      simp only [List.length_append, List.length_singleton] at hh
      omega
    | cons c tail =>
      have hbc : b = c := hright hab hc.right_of_append.rel
      exact hbc ▸ List.mem_append_right _ (by simp)
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    by_cases hpre : pre = []
    · subst pre
      simp only [List.nil_append] at *
      have hlong : (b :: a :: post).IsChain E := hc.cons_cons hba
      have hh := hmax (List.mem_cons_of_mem _ hx) hlong
      simp only [List.length_cons] at hh
      omega
    · have hlast : E (pre.getLast hpre) a :=
        hc.rel_getLast_head_of_append hpre (by simp)
      have heq : b = pre.getLast hpre := hleft hba hlast
      rw [heq]
      exact List.mem_append_left _ (List.getLast_mem hpre)

end RamseyGroups
