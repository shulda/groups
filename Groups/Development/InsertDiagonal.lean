module

public import Groups.Development.CapEdge
public import Groups.Development.DeleteEdge

@[expose] public section

/-! Add a diagonal that divides a face without changing its vertices. -/

namespace RamseyGroups.DartMap

open Equiv Equiv.Perm Relation PermutationEuler

variable {A : Type*} [DecidableEq A]

/-- Enlarge a dart permutation by inserting a new dart after each of two old
darts. The old steps are recovered by following each new dart through. -/
def insertTwoDarts (p : Perm A) (a b : A) : Perm (A ⊕ Bool) :=
  Perm.sumCongr p 1 * swap (.inl a) (.inr false) * swap (.inl b) (.inr true)

private theorem insertTwoDarts_apply (p : Perm A) (a b : A) (x : A ⊕ Bool) :
    insertTwoDarts p a b x =
      Perm.sumCongr p 1 (swap (.inl a) (.inr false) (swap (.inl b) (.inr true) x)) := rfl

theorem insertTwoDarts_first (p : Perm A) {a b : A} (hab : a ≠ b) :
    insertTwoDarts p a b (.inl a) = .inr false := by
  rw [insertTwoDarts_apply,
    swap_apply_of_ne_of_ne (x := (Sum.inl a : A ⊕ Bool)) (by simpa using hab) (by simp),
    swap_apply_left]
  rfl

theorem insertTwoDarts_second (p : Perm A) (a b : A) :
    insertTwoDarts p a b (.inl b) = .inr true := by
  rw [insertTwoDarts_apply, swap_apply_left,
    swap_apply_of_ne_of_ne (x := (Sum.inr true : A ⊕ Bool)) (by simp) (by simp)]
  rfl

theorem insertTwoDarts_new_first (p : Perm A) (a b : A) :
    insertTwoDarts p a b (.inr false) = .inl (p a) := by
  rw [insertTwoDarts_apply,
    swap_apply_of_ne_of_ne (x := (Sum.inr false : A ⊕ Bool)) (by simp) (by simp),
    swap_apply_right]
  rfl

theorem insertTwoDarts_new_second (p : Perm A) {a b : A} (hab : a ≠ b) :
    insertTwoDarts p a b (.inr true) = .inl (p b) := by
  rw [insertTwoDarts_apply, swap_apply_right,
    swap_apply_of_ne_of_ne (x := (Sum.inl b : A ⊕ Bool)) (by simpa using hab.symm) (by simp)]
  rfl

theorem insertTwoDarts_other (p : Perm A) {a b x : A} (ha : x ≠ a) (hb : x ≠ b) :
    insertTwoDarts p a b (.inl x) = .inl (p x) := by
  rw [insertTwoDarts_apply,
    swap_apply_of_ne_of_ne (x := (Sum.inl x : A ⊕ Bool)) (by simpa using hb) (by simp),
    swap_apply_of_ne_of_ne (x := (Sum.inl x : A ⊕ Bool)) (by simpa using ha) (by simp)]
  rfl

/-- Inserting fresh darts preserves which old darts belong to the same cycle. -/
theorem sameCycle_insertTwoDarts_old [Finite A] (p : Perm A) (a b x y : A) :
    (insertTwoDarts p a b).SameCycle (.inl x) (.inl y) ↔ p.SameCycle x y := by
  let p₀ := p.sumCongr (1 : Perm Bool)
  let p₁ := p₀ * swap (.inl a) (.inr false)
  let p₂ := insertTwoDarts p a b
  have h₁ : p₁.symm (.inr false) = .inl a := by
    apply p₁.injective
    rw [apply_symm_apply]
    change Sum.inr false = p₀ (swap (.inl a) (.inr false) (.inl a))
    rw [swap_apply_left]
    rfl
  have h₂ : p₂.symm (.inr true) = .inl b := by
    apply p₂.injective
    rw [apply_symm_apply]
    exact (insertTwoDarts_second p a b).symm
  have hfreeze₁ : freeze p₁ (.inr false) = p₀ := by
    rw [freeze_eq_mul_swap, h₁, swap_comm (Sum.inr false) (Sum.inl a)]
    exact mul_swap_mul_self _ _ _
  have hfreeze₂ : freeze p₂ (.inr true) = p₁ := by
    rw [freeze_eq_mul_swap, h₂, swap_comm (Sum.inr true) (Sum.inl b)]
    exact mul_swap_mul_self _ _ _
  change p₂.SameCycle (.inl x) (.inl y) ↔ _
  rw [← sameCycle_freeze_iff (a := .inr true) p₂ (by simp) (by simp), hfreeze₂,
    ← sameCycle_freeze_iff (a := .inr false) p₁ (by simp) (by simp), hfreeze₁]
  have hpow (n : ℤ) : p₀ ^ n = (p ^ n).sumCongr (1 ^ n) :=
    ((sumCongrHom A Bool).map_zpow (p, 1) n).symm
  constructor
  · rintro ⟨n, h⟩
    rw [hpow, Perm.sumCongr_apply, Sum.map_inl] at h
    exact ⟨n, Sum.inl.inj h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, by rw [hpow, Perm.sumCongr_apply, Sum.map_inl, h]⟩

/-- Add the new edge, leaving the old edge pairs intact. -/
abbrev diagonalFlip (flip : Perm A) : Perm (A ⊕ Bool) := capFace flip

/-- Cut the face at two positions and connect both cuts to the new edge. -/
def diagonalFace (face : Perm A) (a b : A) : Perm (A ⊕ Bool) :=
  insertTwoDarts (face * swap a b) a b

theorem diagonalFace_first (face : Perm A) {a b : A} (hab : a ≠ b) :
    diagonalFace face a b (.inl a) = .inr false :=
  insertTwoDarts_first _ hab

theorem diagonalFace_second (face : Perm A) (a b : A) :
    diagonalFace face a b (.inl b) = .inr true :=
  insertTwoDarts_second _ _ _

theorem diagonalFace_new_first (face : Perm A) (a b : A) :
    diagonalFace face a b (.inr false) = .inl (face b) := by
  rw [diagonalFace, insertTwoDarts_new_first, mul_apply, swap_apply_left]

theorem diagonalFace_new_second (face : Perm A) {a b : A} (hab : a ≠ b) :
    diagonalFace face a b (.inr true) = .inl (face a) := by
  rw [diagonalFace, insertTwoDarts_new_second _ hab, mul_apply, swap_apply_right]

theorem diagonalFace_other (face : Perm A) {a b x : A} (ha : x ≠ a) (hb : x ≠ b) :
    diagonalFace face a b (.inl x) = .inl (face x) := by
  rw [diagonalFace, insertTwoDarts_other _ ha hb, mul_apply, swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq A] in
theorem diagonalFlip_involutive {flip : Perm A} (h : Function.Involutive flip) :
    Function.Involutive (diagonalFlip flip) := by
  rintro (a | b)
  · exact congrArg Sum.inl (h a)
  · cases b <;> rfl

omit [DecidableEq A] in
theorem diagonalFlip_ne_self {flip : Perm A} (h : ∀ x, flip x ≠ x) (x : A ⊕ Bool) :
    diagonalFlip flip x ≠ x := by
  rcases x with x | b
  · exact fun he => h x (Sum.inl.inj he)
  · cases b <;> simp

/-- The two new darts only subdivide old vertex rotations. -/
theorem diagonalRotation (flip face : Perm A) {a b : A} (hab : a ≠ b)
    (hi : Function.Involutive flip) :
    diagonalFace face a b * diagonalFlip flip =
      insertTwoDarts (face * flip) (flip a) (flip b) := by
  have hab' : flip a ≠ flip b := flip.injective.ne hab
  ext x
  rcases x with x | c
  · change diagonalFace face a b (.inl (flip x)) =
      insertTwoDarts (face * flip) (flip a) (flip b) (.inl x)
    by_cases ha : x = flip a
    · subst x
      rw [hi a, diagonalFace_first _ hab, insertTwoDarts_first _ hab']
    · by_cases hb : x = flip b
      · subst x
        rw [hi b, diagonalFace_second, insertTwoDarts_second]
      · have hxa : flip x ≠ a := fun h => ha ((hi x).symm.trans (congrArg flip h))
        have hxb : flip x ≠ b := fun h => hb ((hi x).symm.trans (congrArg flip h))
        rw [diagonalFace_other _ hxa hxb, insertTwoDarts_other _ ha hb, mul_apply]
  · cases c
    · change diagonalFace face a b (.inr true) = _
      rw [diagonalFace_new_second _ hab, insertTwoDarts_new_first, mul_apply, hi a]
    · change diagonalFace face a b (.inr false) = _
      rw [diagonalFace_new_first, insertTwoDarts_new_second _ hab', mul_apply, hi b]

theorem diagonalRotation_sameCycle_old [Finite A] (flip face : Perm A) {a b : A} (hab : a ≠ b)
    (hi : Function.Involutive flip) (x y : A) :
    (diagonalFace face a b * diagonalFlip flip).SameCycle (.inl x) (.inl y) ↔
      (face * flip).SameCycle x y := by
  rw [diagonalRotation _ _ hab hi, sameCycle_insertTwoDarts_old]

/-- A diagonal between distinct vertices preserves looplessness. -/
theorem diagonal_loopless [Finite A] {flip face : Perm A} {a b : A} (hab : a ≠ b)
    (hi : Function.Involutive flip) (hsep : ¬ (face * flip).SameCycle (flip a) (flip b))
    (hloop : ∀ x, ¬ (face * flip).SameCycle x (flip x)) (x : A ⊕ Bool) :
    ¬ (diagonalFace face a b * diagonalFlip flip).SameCycle x (diagonalFlip flip x) := by
  let r := diagonalFace face a b * diagonalFlip flip
  have hfalse : r.SameCycle (.inl (flip a)) (.inr false) := ⟨1, by
    rw [zpow_one, show r = _ from diagonalRotation flip face hab hi,
      insertTwoDarts_first _ (flip.injective.ne hab)]⟩
  have htrue : r.SameCycle (.inl (flip b)) (.inr true) := ⟨1, by
    rw [zpow_one, show r = _ from diagonalRotation flip face hab hi, insertTwoDarts_second]⟩
  have hnew : ¬ r.SameCycle (.inr false) (.inr true) := fun h =>
    hsep ((diagonalRotation_sameCycle_old flip face hab hi _ _).mp
      (hfalse.trans (h.trans htrue.symm)))
  rcases x with x | c
  · exact fun h => hloop x ((diagonalRotation_sameCycle_old flip face hab hi _ _).mp h)
  · cases c
    · exact hnew
    · exact fun h => hnew h.symm

/-- An old face step across a cut is replaced by traversing the new edge
between two face steps. -/
theorem reaches_diagonal_of_old {flip face : Perm A} {a b x y : A} (hab : a ≠ b)
    (hxy : Reaches flip face x y) :
    Reaches (diagonalFlip flip) (diagonalFace face a b) (.inl x) (.inl y) := by
  let newFlip := diagonalFlip flip
  let newFace := diagonalFace face a b
  have h₀ : Reaches newFlip newFace (.inr false) (.inr true) :=
    reaches_flip newFlip newFace (.inr false)
  induction hxy with
  | rel u v h =>
    rcases h with rfl | rfl
    · exact reaches_flip newFlip newFace (.inl u)
    · have hp := reaches_face newFlip newFace (.inl u)
      change Reaches newFlip newFace (.inl u) (diagonalFace face a b (.inl u)) at hp
      by_cases ha : u = a
      · subst u
        rw [diagonalFace_first _ hab] at hp
        have hq := reaches_face newFlip newFace (.inr true)
        change Reaches newFlip newFace (.inr true) (diagonalFace face a b (.inr true)) at hq
        rw [diagonalFace_new_second _ hab] at hq
        exact .trans _ _ _ hp (.trans _ _ _ h₀ hq)
      · by_cases hb : u = b
        · subst u
          rw [diagonalFace_second] at hp
          have hq := reaches_face newFlip newFace (.inr false)
          change Reaches newFlip newFace (.inr false) (diagonalFace face a b (.inr false)) at hq
          rw [diagonalFace_new_first] at hq
          exact .trans _ _ _ hp (.trans _ _ _ (.symm _ _ h₀) hq)
        · rwa [diagonalFace_other _ ha hb] at hp
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem diagonal_connected {flip face : Perm A} {a b : A} (hab : a ≠ b)
    (hc : ∀ x y, Reaches flip face x y) (x y : A ⊕ Bool) :
    Reaches (diagonalFlip flip) (diagonalFace face a b) x y := by
  have h (x : A ⊕ Bool) :
      Reaches (diagonalFlip flip) (diagonalFace face a b) (.inl a) x := by
    rcases x with x | c
    · exact reaches_diagonal_of_old hab (hc a x)
    · have hp := reaches_face (diagonalFlip flip) (diagonalFace face a b) (.inl a)
      rw [diagonalFace_first _ hab] at hp
      cases c
      · exact hp
      · exact .trans _ _ _ hp
          (reaches_flip (diagonalFlip flip) (diagonalFace face a b) (.inr false))
  exact .trans _ _ _ (.symm _ _ (h x)) (h y)

section Counts

variable [Fintype A]

private theorem cycleCount_add_fixed_darts (p : Perm A) :
    cycleCount (p.sumCongr (1 : Perm Bool)) = cycleCount p + 2 := by
  have hs : (capFace p).SameCycle (.inr false) (.inr true) := ⟨1, by rw [zpow_one]; rfl⟩
  have h := cycleCount_mul_swap_of_sameCycle (capFace p) (by simp) hs
  rw [← sumCongr_one_swap, capFace, sumCongr_mul, mul_one, swap_mul_self] at h
  rw [h, ← capFace, cycleCount_capFace]

/-- Inserting new darts within old cycles preserves the number of cycles. -/
theorem cycleCount_insertTwoDarts (p : Perm A) (a b : A) :
    cycleCount (insertTwoDarts p a b) = cycleCount p := by
  let p₀ := p.sumCongr (1 : Perm Bool)
  let p₁ := p₀ * swap (.inl a) (.inr false)
  have h₀ : ¬ p₀.SameCycle (.inl a) (.inr false) := by
    intro h
    have he := h.eq_of_right (show p₀ (.inr false) = .inr false from rfl)
    cases he
  have h₁ : ¬ p₁.SameCycle (.inl b) (.inr true) := by
    intro h
    have he := h.eq_of_right (show p₁ (.inr true) = .inr true by
      change p₀ (swap (.inl a) (.inr false) (.inr true)) = _
      rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl)
    cases he
  have hsplit₀ := cycleCount_mul_swap_of_not_sameCycle p₀ h₀
  have hsplit₁ := cycleCount_mul_swap_of_not_sameCycle p₁ h₁
  change cycleCount p₁ + 1 = cycleCount p₀ at hsplit₀
  change cycleCount (insertTwoDarts p a b) + 1 = cycleCount p₁ at hsplit₁
  have hcount : cycleCount p₀ = cycleCount p + 2 := cycleCount_add_fixed_darts p
  omega

theorem cycleCount_diagonalFace (face : Perm A) {a b : A} (hab : a ≠ b)
    (h : face.SameCycle a b) :
    cycleCount (diagonalFace face a b) = cycleCount face + 1 := by
  rw [diagonalFace, cycleCount_insertTwoDarts, cycleCount_mul_swap_of_sameCycle _ hab h]

theorem cycleCount_diagonalRotation (flip face : Perm A) {a b : A} (hab : a ≠ b)
    (hi : Function.Involutive flip) :
    cycleCount (diagonalFace face a b * diagonalFlip flip) = cycleCount (face * flip) := by
  rw [diagonalRotation _ _ hab hi, cycleCount_insertTwoDarts]

/-- Inserting a diagonal across a face preserves the Euler characteristic. -/
theorem diagonal_euler {flip face : Perm A} {a b : A} (hab : a ≠ b)
    (hi : Function.Involutive flip) (hface : face.SameCycle a b)
    (he : cycleCount face + cycleCount flip + cycleCount (face * flip) = Fintype.card A + 2) :
    cycleCount (diagonalFace face a b) + cycleCount (diagonalFlip flip) +
      cycleCount (diagonalFace face a b * diagonalFlip flip) = Fintype.card (A ⊕ Bool) + 2 := by
  rw [cycleCount_diagonalFace _ hab hface, cycleCount_diagonalRotation _ _ hab hi,
    cycleCount_capFace, Fintype.card_sum, Fintype.card_bool]
  omega

end Counts

end RamseyGroups.DartMap
