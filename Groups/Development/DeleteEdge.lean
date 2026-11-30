module

public import Groups.Development.SwapCycles

@[expose] public section

namespace RamseyGroups.PermutationEuler

open Equiv Equiv.Perm

/-- Switching successors in two distinct cycles joins the two selected letters. -/
theorem sameCycle_mul_swap_of_not_sameCycle {A : Type*} [Finite A] [DecidableEq A]
    (p : Perm A) {a b : A} (h : ¬ p.SameCycle a b) : (p * swap a b).SameCycle a b := by
  have hback : p.SameCycle (p b) b := sameCycle_apply_left.mpr SameCycle.rfl
  have hex : ∃ n : ℕ, (p ^ n) (p b) = b := hback.exists_nat_pow_eq
  let n := Nat.find hex
  let q := p * swap a b
  have hpow (k : ℕ) (hk : k ≤ n) : (q ^ k) (p b) = (p ^ k) (p b) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hka : (p ^ k) (p b) ≠ a := by
        intro e
        have hs : p.SameCycle (p b) a := ⟨k, by rwa [zpow_natCast]⟩
        exact h (hs.symm.trans hback)
      have hkb : (p ^ k) (p b) ≠ b := Nat.find_min hex (Nat.lt_of_succ_le hk)
      simp only [pow_succ', mul_apply, ih (Nat.le_of_succ_le hk), q,
        swap_apply_of_ne_of_ne hka hkb]
  have hforward : q.SameCycle a (p b) := ⟨1, by simp only [zpow_one, q, mul_apply, swap_apply_left]⟩
  exact hforward.trans ⟨n, by rw [zpow_natCast, hpow n le_rfl]; exact Nat.find_spec hex⟩

/-- Switching successors in two distinct cycles reduces the cycle count by one. -/
theorem cycleCount_mul_swap_of_not_sameCycle {A : Type*} [Fintype A] [DecidableEq A]
    (p : Perm A) {a b : A} (h : ¬ p.SameCycle a b) :
    cycleCount (p * swap a b) + 1 = cycleCount p := by
  have hab : a ≠ b := fun he => h (he.sameCycle p)
  have hc := cycleCount_mul_swap_of_sameCycle (p * swap a b) hab
    (sameCycle_mul_swap_of_not_sameCycle p h)
  simpa only [mul_assoc, swap_mul_self, mul_one] using hc.symm

end RamseyGroups.PermutationEuler

namespace RamseyGroups.DartMap

open Equiv PermutationEuler

variable {A : Type*} [DecidableEq A]

/-- Shorten the cycle at one point by making that point fixed. -/
def freeze (p : Equiv.Perm A) (a : A) : Equiv.Perm A :=
  Equiv.swap a (p a) * p

@[simp] theorem freeze_self (p : Equiv.Perm A) (a : A) : freeze p a a = a := by
  simp only [freeze, Equiv.Perm.mul_apply, Equiv.swap_apply_right]

theorem freeze_apply_of_ne (p : Equiv.Perm A) {a x : A} (hx : x ≠ a) :
    freeze p a x = if p x = a then p a else p x := by
  by_cases hp : p x = a
  · rw [freeze, Equiv.Perm.mul_apply, hp, Equiv.swap_apply_left, ite_eq_left rfl]
  · rw [ite_eq_right hp, freeze, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hp (fun h => hx (p.injective h))]

@[simp] theorem freeze_of_fixed (p : Equiv.Perm A) {a : A} (ha : p a = a) : freeze p a = p := by
  change Equiv.swap a (p a) * p = p
  rw [ha, Equiv.swap_self]
  exact one_mul p

theorem freeze_eq_mul_swap (p : Equiv.Perm A) (a : A) :
    freeze p a = p * Equiv.swap a (p.symm a) := by
  ext x
  by_cases hxa : x = a
  · subst x
    rw [freeze_self, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  by_cases hxp : x = p.symm a
  · subst x
    rw [freeze_apply_of_ne p hxa, Equiv.apply_symm_apply, ite_eq_left rfl,
      Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  · have hpx : p x ≠ a := fun h => hxp ((p.symm_apply_apply x).symm.trans (congrArg p.symm h))
    rw [freeze_apply_of_ne p hxa, ite_eq_right hpx, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxp]

theorem cycleCount_freeze [Fintype A] (p : Equiv.Perm A) (a : A) :
    cycleCount (freeze p a) = cycleCount p + if p a = a then 0 else 1 := by
  by_cases ha : p a = a
  · rw [freeze_of_fixed p ha, ite_eq_left ha, Nat.add_zero]
  · have hn : a ≠ p.symm a := by
      intro h
      exact ha ((congrArg p h).trans (p.apply_symm_apply _))
    have hc : p.SameCycle a (p.symm a) := ⟨-1, by simp⟩
    rw [freeze_eq_mul_swap, ite_eq_right ha]
    exact cycleCount_mul_swap_of_sameCycle p hn hc

/-- Cutting a point out of a cycle preserves the orbit on surviving points. -/
theorem sameCycle_freeze_iff [Finite A] (p : Equiv.Perm A) {a x y : A} (hx : x ≠ a) (hy : y ≠ a) :
    (freeze p a).SameCycle x y ↔ p.SameCycle x y := by
  have hstep (z : A) : p.SameCycle z (freeze p a z) := by
    by_cases hz : z = a
    · subst z
      rw [freeze_self]
    rw [freeze_apply_of_ne p hz]
    by_cases he : p z = a
    · rw [ite_eq_left he, ← he]
      exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr
        Equiv.Perm.SameCycle.rfl)
    · rw [ite_eq_right he]
      exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  let project : A → A := fun u => if u = a then p a else u
  have hproject (z : A) : (freeze p a).SameCycle (project z) (project (p z)) := by
    by_cases hz : z = a
    · subst z
      by_cases hpa : p a = a <;> simp [project, hpa, Equiv.Perm.SameCycle.rfl]
    · have hproj : project z = z := ite_eq_right hz
      have hnext : project (p z) = freeze p a z := (freeze_apply_of_ne p hz).symm
      rw [hproj, hnext]
      exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h hy
    induction k with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hstep _)
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    have horbit : ∀ n : ℕ, (freeze p a).SameCycle (project x) (project ((p ^ n) x)) := by
      intro n
      induction n with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (hproject _)
    simpa only [project, ite_eq_right hx, ite_eq_right hy] using horbit k

/-- Freeze two points whose immediate successors are not one another. -/
def freezePair (p : Equiv.Perm A) (a b : A) : Equiv.Perm A :=
  Equiv.swap a (p a) * Equiv.swap b (p b) * p

theorem freezePair_eq (p : Equiv.Perm A) {a b : A} (hab : a ≠ b) (hpa : p a ≠ b) :
    freezePair p a b = freeze (freeze p b) a := by
  have he : freeze p b a = p a := by rw [freeze_apply_of_ne p hab, ite_eq_right hpa]
  simp only [freezePair, freeze, Equiv.Perm.mul_apply, mul_assoc]
  have h : Equiv.swap b (p b) (p a) = p a :=
    Equiv.swap_apply_of_ne_of_ne hpa (fun h => hab (p.injective h))
  rw [h]

theorem freezePair_left (p : Equiv.Perm A) {a b : A} (hab : a ≠ b) (hpa : p a ≠ b) :
    freezePair p a b a = a := by
  rw [freezePair_eq p hab hpa, freeze_self]

theorem freezePair_right (p : Equiv.Perm A) {a b : A} (hab : a ≠ b)
    (hpa : p a ≠ b) : freezePair p a b b = b := by
  rw [freezePair_eq p hab hpa, freeze_apply_of_ne _ hab.symm, freeze_self,
    ite_eq_right hab.symm]

theorem cycleCount_freezePair [Fintype A] (p : Equiv.Perm A) {a b : A} (hab : a ≠ b)
    (hpa : p a ≠ b) :
    cycleCount (freezePair p a b) =
      cycleCount p + (if p a = a then 0 else 1) + (if p b = b then 0 else 1) := by
  have he : freeze p b a = p a := by rw [freeze_apply_of_ne p hab, ite_eq_right hpa]
  rw [freezePair_eq p hab hpa, cycleCount_freeze, cycleCount_freeze, he, add_right_comm]

theorem freezePair_apply (p : Equiv.Perm A) {a b x : A}
    (hab : a ≠ b) (hpa : p a ≠ b) (hpb : p b ≠ a) (hxa : x ≠ a) (hxb : x ≠ b) :
    freezePair p a b x = if p x = a then p a else if p x = b then p b else p x := by
  have he : freeze p b a = p a := by rw [freeze_apply_of_ne p hab, ite_eq_right hpa]
  rw [freezePair_eq p hab hpa, freeze_apply_of_ne _ hxa, freeze_apply_of_ne p hxb, he]
  by_cases hx : p x = b
  · simp [hx, hpb]
  · simp [hx]

/-- The carrier after removing one edge and its reverse dart. -/
abbrev EdgeComplement (a b : A) := {x : A // x ≠ a ∧ x ≠ b}

omit [DecidableEq A] in
theorem mem_compl_pair_perm_iff {p : Equiv.Perm A} {a b : A}
    (ha : p a = a) (hb : p b = b) (x : A) :
    (p x ≠ a ∧ p x ≠ b) ↔ (x ≠ a ∧ x ≠ b) := by
  have h₁ : p x = a ↔ x = a := ⟨fun h => p.injective (h.trans ha.symm), fun h => h.symm ▸ ha⟩
  have h₂ : p x = b ↔ x = b := ⟨fun h => p.injective (h.trans hb.symm), fun h => h.symm ▸ hb⟩
  exact and_congr h₁.not h₂.not

def restrict_edgeComplement {p : Equiv.Perm A} {a b : A}
    (ha : p a = a) (hb : p b = b) : Equiv.Perm (EdgeComplement a b) :=
  p.subtypePerm (mem_compl_pair_perm_iff ha hb)

/-- Removing two fixed points removes exactly two cycles. -/
theorem cycleCount_restrict_edgeComplement [Fintype A] {p : Equiv.Perm A} {a b : A}
    (hab : a ≠ b) (ha : p a = a) (hb : p b = b) :
    cycleCount (restrict_edgeComplement ha hb) + 2 = cycleCount p := by
  let s : Set A := {x | x ≠ a ∧ x ≠ b}
  let t : Set A := {x | x = a ∨ x = b}
  have hs : ∀ x, p x ∈ s ↔ x ∈ s := mem_compl_pair_perm_iff ha hb
  have h₁ (x : A) : p x = a ↔ x = a :=
    ⟨fun h => p.injective (h.trans ha.symm), fun h => h.symm ▸ ha⟩
  have h₂ (x : A) : p x = b ↔ x = b :=
    ⟨fun h => p.injective (h.trans hb.symm), fun h => h.symm ▸ hb⟩
  have ht (x : A) : p x ∈ t ↔ x ∈ t := or_congr (h₁ x) (h₂ x)
  have hd : ∀ x, x ∈ s → x ∉ t := fun _ h h' => h'.elim h.1 h.2
  have hcover (x : A) : x ∈ s ∨ x ∈ t := by
    change (x ≠ a ∧ x ≠ b) ∨ (x = a ∨ x = b)
    tauto
  let : Fintype t := Fintype.ofFinset {a, b} (by simp [t])
  have hcard : Fintype.card t = 2 := by
    rw [Fintype.card_of_subtype ({a, b} : Finset A) (by simp [t]), Finset.card_pair hab]
  have hid : p.subtypePerm ht = 1 := by
    ext x
    change p x.val = x.val
    rcases x.property with h | h <;> rw [h] <;> assumption
  have hpart := cycleCount_restrict_partition p s t hs ht hd hcover
  rw [hid] at hpart
  have hc : cycleCount (1 : Equiv.Perm t) = 2 := by simp [cycleCount, hcard]
  rw [hc] at hpart
  exact hpart.symm

/-- First return of a permutation to the complement of two points. -/
def skipPair (p : Equiv.Perm A) {a b : A} (hab : a ≠ b) (hpa : p a ≠ b) :
    Equiv.Perm (EdgeComplement a b) :=
  restrict_edgeComplement (freezePair_left p hab hpa) (freezePair_right p hab hpa)

theorem skipPair_apply (p : Equiv.Perm A) {a b : A} (hab : a ≠ b) (hpa : p a ≠ b)
    (hpb : p b ≠ a) (x : EdgeComplement a b) :
    (skipPair p hab hpa x).val =
      if p x.val = a then p a else if p x.val = b then p b else p x.val :=
  freezePair_apply p hab hpa hpb x.2.1 x.2.2

theorem sameCycle_skipPair_iff [Finite A] (p : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hpa : p a ≠ b) (x y : EdgeComplement a b) :
    (skipPair p hab hpa).SameCycle x y ↔ p.SameCycle x.val y.val := by
  unfold skipPair restrict_edgeComplement
  rw [Equiv.Perm.sameCycle_subtypePerm, freezePair_eq p hab hpa,
    sameCycle_freeze_iff _ x.2.1 y.2.1, sameCycle_freeze_iff _ x.2.2 y.2.2]

theorem cycleCount_skipPair [Fintype A] (p : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hpa : p a ≠ b) :
    cycleCount (skipPair p hab hpa) + 2 =
      cycleCount p + (if p a = a then 0 else 1) + (if p b = b then 0 else 1) := by
  rw [skipPair, cycleCount_restrict_edgeComplement hab, cycleCount_freezePair p hab hpa]

/-- Deleting an edge removes the two-cycle of the flip permutation. -/
def deleteFlip (flip : Equiv.Perm A) {a b : A} (hf : flip a = b) (hg : flip b = a) :
    Equiv.Perm (EdgeComplement a b) :=
  restrict_edgeComplement (p := flip * Equiv.swap a b)
    (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hg])
    (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hf])

theorem cycleCount_deleteFlip [Fintype A] (flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) :
    cycleCount (deleteFlip flip hf hg) + 1 = cycleCount flip := by
  have hc : flip.SameCycle a b := ⟨1, by simpa using hf⟩
  have h := cycleCount_mul_swap_of_sameCycle flip hab hc
  have hd : cycleCount (deleteFlip flip hf hg) + 2 = cycleCount (flip * Equiv.swap a b) :=
    cycleCount_restrict_edgeComplement hab _ _
  omega

theorem deleteFlip_apply (flip : Equiv.Perm A) {a b : A}
    (hf : flip a = b) (hg : flip b = a) (x : EdgeComplement a b) :
    (deleteFlip flip hf hg x).val = flip x.val := by
  change flip (Equiv.swap a b x.val) = flip x.val
  rw [Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]

theorem deleteFlip_involutive (flip : Equiv.Perm A) {a b : A}
    (hf : flip a = b) (hg : flip b = a) (h : Function.Involutive flip) :
    Function.Involutive (deleteFlip flip hf hg) := by
  intro x
  apply Subtype.ext
  rw [deleteFlip_apply, deleteFlip_apply, h]

theorem deleteFlip_has_no_fixed (flip : Equiv.Perm A) {a b : A}
    (hf : flip a = b) (hg : flip b = a) (h : ∀ x, flip x ≠ x) :
    ∀ x, deleteFlip flip hf hg x ≠ x := by
  intro x he
  exact h x.val ((deleteFlip_apply flip hf hg x).symm.trans (congrArg Subtype.val he))

/-- The face after deleting an edge is obtained by switching its face
successors before skipping the two deleted darts. -/
theorem skipped_face_mul_deleteFlip (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hr : (face * flip) a ≠ b)
    (hinv : Function.Involutive flip) :
    skipPair (face * flip) hab hr * deleteFlip flip hf hg =
      skipPair (face * Equiv.swap a b) hab (by simpa only [Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, hf] using hr) := by
  have e₁ : (face * Equiv.swap a b) a = (face * flip) a := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hf]
  have e₂ : (face * Equiv.swap a b) b = (face * flip) b := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hg]
  ext x
  change (freezePair (face * flip) a b * (flip * Equiv.swap a b)) x.val =
    freezePair (face * Equiv.swap a b) a b x.val
  have he : freezePair (face * flip) a b * (flip * Equiv.swap a b) =
      freezePair (face * Equiv.swap a b) a b := by
    simp only [freezePair, e₁, e₂]
    simp only [mul_assoc]
    have hflip : flip * flip = 1 := by
      ext y
      exact hinv y
    rw [← mul_assoc flip flip, hflip, one_mul]
  rw [he]

/-- The deletion keeps the rotation order and skips the deleted darts. -/
abbrev deleteRotation (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hr : (face * flip) a ≠ b) :=
  skipPair (face * flip) hab hr

/-- The new face permutation of the dart map after deleting an edge. -/
def deleteFace (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hr : (face * flip) a ≠ b) :
    Equiv.Perm (EdgeComplement a b) :=
  deleteRotation face flip hab hr * deleteFlip flip hf hg

theorem deleteFace_mul_deleteFlip (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hr : (face * flip) a ≠ b)
    (hinv : Function.Involutive flip) :
    deleteFace face flip hab hf hg hr * deleteFlip flip hf hg = deleteRotation face flip hab hr := by
  have h : deleteFlip flip hf hg * deleteFlip flip hf hg = 1 :=
    Equiv.ext (deleteFlip_involutive flip hf hg hinv)
  rw [deleteFace, mul_assoc, h, mul_one]

/-- Deleting a nonleaf edge between distinct faces merges those two faces. -/
theorem cycleCount_deleteFace_of_distinct [Fintype A] (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hr : (face * flip) a ≠ b)
    (hinv : Function.Involutive flip) (hfaces : ¬ face.SameCycle a b)
    (ha : (face * flip) a ≠ a) (hb : (face * flip) b ≠ b) :
    cycleCount (deleteFace face flip hab hf hg hr) + 1 = cycleCount face := by
  unfold deleteFace deleteRotation
  rw [skipped_face_mul_deleteFlip face flip hab hf hg hr hinv]
  have he := cycleCount_skipPair (face * Equiv.swap a b) hab
    (by simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hf] using hr)
  have hmerge := cycleCount_mul_swap_of_not_sameCycle face hfaces
  have ea : (face * Equiv.swap a b) a ≠ a := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hf] using ha
  have eb : (face * Equiv.swap a b) b ≠ b := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hg] using hb
  rw [ite_eq_right ea, ite_eq_right eb] at he
  omega

/-- The face orbit survives deletion of a leaf at the first dart. -/
theorem cycleCount_deleteFace_of_leaf [Fintype A] (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hr : (face * flip) a ≠ b)
    (hinv : Function.Involutive flip) (ha : (face * flip) a = a) (hb : (face * flip) b ≠ b) :
    cycleCount (deleteFace face flip hab hf hg hr) = cycleCount face := by
  unfold deleteFace deleteRotation
  rw [skipped_face_mul_deleteFlip face flip hab hf hg hr hinv]
  have he := cycleCount_skipPair (face * Equiv.swap a b) hab
    (by simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hf] using hr)
  have hfa : face b = a := by simpa only [Equiv.Perm.mul_apply, hf] using ha
  have hs : face.SameCycle a b := (show face.SameCycle b a from ⟨1, by simpa using hfa⟩).symm
  have hsplit := cycleCount_mul_swap_of_sameCycle face hab hs
  have ea : (face * Equiv.swap a b) a = a := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hf] using ha
  have eb : (face * Equiv.swap a b) b ≠ b := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hg] using hb
  rw [ite_eq_left ea, ite_eq_right eb] at he
  omega

end RamseyGroups.DartMap
