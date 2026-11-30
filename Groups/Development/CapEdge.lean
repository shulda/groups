module

public import Groups.Development.DartSwitch

@[expose] public section

/-! Attach a two-dart face along an existing edge of a dart map. -/

namespace RamseyGroups.DartMap

open Equiv Equiv.Perm Relation PermutationEuler

variable {A : Type*}

/-- The old faces remain, and the two new darts form a face. -/
def capFace (face : Perm A) : Perm (A ⊕ Bool) := Perm.sumCongr face (swap false true)

@[simp] theorem capFace_old (face : Perm A) (x : A) :
    capFace face (.inl x) = .inl (face x) := rfl

@[simp] theorem capFace_new (face : Perm A) (b : Bool) :
    capFace face (.inr b) = .inr (!b) := by cases b <;> rfl

private theorem capFace_zpow (face : Perm A) (n : ℤ) :
    capFace face ^ n = (face ^ n).sumCongr (swap false true ^ n) :=
  ((sumCongrHom A Bool).map_zpow (face, swap false true) n).symm

/-- Adjoining a cap preserves the face cycles on the old darts. -/
theorem capFace_sameCycle_old (face : Perm A) (x y : A) :
    (capFace face).SameCycle (.inl x) (.inl y) ↔ face.SameCycle x y := by
  constructor
  · rintro ⟨n, h⟩
    rw [capFace_zpow, Perm.sumCongr_apply, Sum.map_inl] at h
    exact ⟨n, Sum.inl.inj h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, by rw [capFace_zpow, Perm.sumCongr_apply, Sum.map_inl, h]⟩

/-- The cap face is disjoint from every old face. -/
theorem capFace_not_sameCycle_old_new (face : Perm A) (x : A) (b : Bool) :
    ¬ (capFace face).SameCycle (.inl x) (.inr b) := by
  rintro ⟨n, h⟩
  rw [capFace_zpow, Perm.sumCongr_apply, Sum.map_inl] at h
  cases h

/-- The new face has the two opposite labels of the old edge. -/
def capLabel {X : Type*} (label : A → X) (inverse : X → X) (a : A) : A ⊕ Bool → X
  | .inl x => label x
  | .inr false => inverse (label a)
  | .inr true => label a

/-- Each cap dart takes the inverse label of its own old partner. -/
def capEdgeLabel {X : Type*} (flip : Perm A) (label : A → X) (inverse : X → X)
    (a : A) : A ⊕ Bool → X
  | .inl x => label x
  | .inr false => inverse (label a)
  | .inr true => inverse (label (flip a))

variable [DecidableEq A]

/-- The two old partners are re-paired with the two new darts. -/
def capFlip (flip : Perm A) (a : A) : Perm (A ⊕ Bool) :=
  switchFlip (Perm.sumCongr flip (swap false true)) (.inl (flip a)) (.inr false)

section Flip

variable {flip face : Perm A} {a : A}
private theorem capFlip_apply (flip : Perm A) (a : A) (x : A ⊕ Bool) :
    capFlip flip a x = swap (.inl (flip a)) (.inr false)
      (Perm.sumCongr flip (swap false true) (swap (.inl (flip a)) (.inr false) x)) := rfl

theorem capFlip_first (ha : flip a ≠ a) :
    capFlip flip a (.inl a) = .inr false := by
  rw [capFlip_apply, swap_apply_of_ne_of_ne (x := (Sum.inl a : A ⊕ Bool))
    (by simpa using ha.symm) (by simp), Perm.sumCongr_apply, Sum.map_inl, swap_apply_left]

theorem capFlip_second : capFlip flip a (.inl (flip a)) = .inr true := by
  simp only [capFlip_apply, swap_apply_left, Perm.sumCongr_apply, Sum.map_inr]
  exact swap_apply_of_ne_of_ne (by simp) (by simp)

theorem capFlip_new_first (hi : Function.Involutive flip) (ha : flip a ≠ a) :
    capFlip flip a (.inr false) = .inl a := by
  rw [capFlip_apply, swap_apply_right, Perm.sumCongr_apply, Sum.map_inl, hi a]
  exact swap_apply_of_ne_of_ne (by simpa using ha.symm) (by simp)

theorem capFlip_new_second : capFlip flip a (.inr true) = .inl (flip a) := by
  rw [capFlip_apply, swap_apply_of_ne_of_ne (x := (Sum.inr true : A ⊕ Bool))
    (by simp) (by simp), Perm.sumCongr_apply, Sum.map_inr, swap_apply_right, swap_apply_right]

theorem capFlip_other {x : A} (hx : x ≠ a) (hy : x ≠ flip a) :
    capFlip flip a (.inl x) = .inl (flip x) := by
  rw [capFlip_apply, swap_apply_of_ne_of_ne (x := (Sum.inl x : A ⊕ Bool))
    (by simpa using hy) (by simp), Perm.sumCongr_apply, Sum.map_inl]
  exact swap_apply_of_ne_of_ne (by simpa using hx) (by simp)

theorem capFlip_involutive (hi : Function.Involutive flip) :
    Function.Involutive (capFlip flip a) := by
  apply switchFlip_involutive
  intro x
  rcases x with x | b
  · exact congrArg Sum.inl (hi x)
  · cases b <;> rfl

theorem capFlip_ne_self (hf : ∀ x, flip x ≠ x) (x : A ⊕ Bool) :
    capFlip flip a x ≠ x := by
  apply switchFlip_ne_self
  intro y
  rcases y with y | b
  · exact fun he => hf y (Sum.inl.inj he)
  · cases b <;> simp

/-- The extended labels remain inverse on partners across the new edges. -/
theorem capFlip_label {X : Type*} (label : A → X) (inverse : X → X)
    (hi : Function.Involutive flip) (h : ∀ x, label (flip x) = inverse (label x))
    (x : A ⊕ Bool) :
    capLabel label inverse a (capFlip flip a x) = inverse (capLabel label inverse a x) := by
  apply switchFlip_label (Perm.sumCongr flip (swap false true)) (capLabel label inverse a) inverse
  · intro y
    rcases y with y | b
    · exact h y
    · cases b
      · change label a = inverse (inverse (label a))
        rw [← h a, ← h (flip a), hi a]
      · rfl
  · exact h a

/-- The cap restores inverse pairing at the selected edge even if its old
partners have different labels. -/
theorem capEdgeFlip_label {X : Type*} (label : A → X) (inverse : X → X)
    (hi : Function.Involutive flip) (ha : flip a ≠ a) (hinv : Function.Involutive inverse)
    (h : ∀ x, x ≠ a → x ≠ flip a → label (flip x) = inverse (label x))
    (x : A ⊕ Bool) :
    capEdgeLabel flip label inverse a (capFlip flip a x) =
      inverse (capEdgeLabel flip label inverse a x) := by
  rcases x with x | b
  · by_cases hx : x = a
    · subst x
      rw [capFlip_first ha]
      rfl
    · by_cases hy : x = flip a
      · subst x
        rw [capFlip_second]
        rfl
      · rw [capFlip_other hx hy]
        exact h x hx hy
  · cases b
    · rw [capFlip_new_first hi ha]
      exact (hinv _).symm
    · rw [capFlip_new_second]
      exact (hinv _).symm

/-- The old edge step is represented by three successive steps through
the cap. Other old steps persist. -/
theorem reaches_capEdge_of_old (hi : Function.Involutive flip) (ha : flip a ≠ a) {x y : A}
    (hxy : Reaches flip face x y) :
    Reaches (capFlip flip a) (capFace face) (.inl x) (.inl y) := by
  have glue : Reaches (capFlip flip a) (capFace face) (.inl a) (.inl (flip a)) := by
    have h₁ := reaches_flip (capFlip flip a) (capFace face) (.inl a)
    have h₂ := reaches_face (capFlip flip a) (capFace face) (.inr false)
    have h₃ := reaches_flip (capFlip flip a) (capFace face) (.inr true)
    rw [capFlip_first ha] at h₁
    rw [capFace_new] at h₂
    rw [capFlip_new_second] at h₃
    exact .trans _ _ _ h₁ (.trans _ _ _ h₂ h₃)
  induction hxy with
  | rel x y h =>
    rcases h with rfl | rfl
    · by_cases hx : x = a
      · subst x
        exact glue
      · by_cases hy : x = flip a
        · subst x
          rw [hi a]
          exact .symm _ _ glue
        · simpa only [capFlip_other hx hy] using
            reaches_flip (capFlip flip a) (capFace face) (.inl x)
    · exact reaches_face (capFlip flip a) (capFace face) (.inl x)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A cap preserves connectedness of the underlying dart map. -/
theorem capEdge_connected (hi : Function.Involutive flip) (ha : flip a ≠ a)
    (hc : ∀ x y, Reaches flip face x y) (x y : A ⊕ Bool) :
    Reaches (capFlip flip a) (capFace face) x y := by
  have h (x : A ⊕ Bool) : Reaches (capFlip flip a) (capFace face) (.inl a) x := by
    rcases x with x | b
    · exact reaches_capEdge_of_old hi ha (hc a x)
    · have h₁ := reaches_flip (capFlip flip a) (capFace face) (.inl a)
      rw [capFlip_first ha] at h₁
      cases b
      · exact h₁
      · exact .trans _ _ _ h₁ (reaches_face (capFlip flip a) (capFace face) (.inr false))
  exact .trans _ _ _ (.symm _ _ (h x)) (h y)

end Flip

section Rotation

variable {B : Type*} [Finite A]

omit [DecidableEq A] [Finite A] in
private theorem sameCycle_step (p : Perm A) (x : A) : p.SameCycle x (p x) :=
  ⟨1, by rw [zpow_one]⟩

omit [DecidableEq A] in
private theorem sameCycle_map_steps (p : Perm A) (q : Perm B) (f : A → B)
    (h : ∀ x, q.SameCycle (f x) (f (p x))) {x y : A} (hxy : p.SameCycle x y) :
    q.SameCycle (f x) (f y) := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => simpa using (SameCycle.rfl (f := q) (x := f x))
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact ih.trans (h _)

private def capRotationProject (flip : Perm A) (a : A) : A ⊕ Bool → A
  | .inl x => x
  | .inr false => flip a
  | .inr true => a

variable {flip face : Perm A} {a : A}

/-- Each of the two new darts is inserted into an existing vertex cycle. -/
theorem capRotation_sameCycle (hi : Function.Involutive flip) (ha : flip a ≠ a) (x y : A) :
    (capFace face * capFlip flip a).SameCycle (.inl x) (.inl y) ↔
      (face * flip).SameCycle x y := by
  let old := face * flip
  let new := capFace face * capFlip flip a
  let f := capRotationProject flip a
  have hnew₀ : new (.inr false) = .inl (old (flip a)) := by
    change capFace face (capFlip flip a (.inr false)) = _
    rw [capFlip_new_first hi ha, capFace_old, mul_apply, hi a]
  have hnew₁ : new (.inr true) = .inl (old a) := by
    change capFace face (capFlip flip a (.inr true)) = _
    rw [capFlip_new_second, capFace_old]
    rfl
  have hold₀ : new (.inl a) = .inr true := by
    change capFace face (capFlip flip a (.inl a)) = _
    rw [capFlip_first ha, capFace_new]
    rfl
  have hold₁ : new (.inl (flip a)) = .inr false := by
    change capFace face (capFlip flip a (.inl (flip a))) = _
    rw [capFlip_second, capFace_new]
    rfl
  have hold {t : A} (hx : t ≠ a) (hy : t ≠ flip a) : new (.inl t) = .inl (old t) := by
    change capFace face (capFlip flip a (.inl t)) = _
    rw [capFlip_other hx hy, capFace_old]
    rfl
  constructor
  · intro h
    exact sameCycle_map_steps new old f (fun z => by
      rcases z with z | b
      · by_cases h₁ : z = a
        · subst z
          rw [hold₀]
          exact SameCycle.rfl
        by_cases h₂ : z = flip a
        · subst z
          rw [hold₁]
          exact SameCycle.rfl
        rw [hold h₁ h₂]
        exact sameCycle_step old z
      · cases b
        · rw [hnew₀]
          exact sameCycle_step old (flip a)
        · rw [hnew₁]
          exact sameCycle_step old a) h
  · intro h
    exact sameCycle_map_steps old new Sum.inl (fun z => by
      by_cases h₁ : z = a
      · subst z
        rw [← hnew₁, ← hold₀]
        exact (sameCycle_step new _).trans (sameCycle_step new _)
      by_cases h₂ : z = flip a
      · subst z
        rw [← hnew₀, ← hold₁]
        exact (sameCycle_step new _).trans (sameCycle_step new _)
      rw [← hold h₁ h₂]
      exact sameCycle_step new _) h

/-- A cap preserves the property that the two ends of every edge lie in
different vertex cycles. -/
theorem capEdge_loopless (hi : Function.Involutive flip) (ha : flip a ≠ a)
    (hloop : ∀ x, ¬ (face * flip).SameCycle x (flip x)) (x : A ⊕ Bool) :
    ¬ (capFace face * capFlip flip a).SameCycle x (capFlip flip a x) := by
  let new := capFace face * capFlip flip a
  have hfalse : new.SameCycle (.inl (flip a)) (.inr false) := by
    have h := sameCycle_step new (.inl (flip a))
    change new.SameCycle _ (capFace face (capFlip flip a (.inl (flip a)))) at h
    simpa [capFlip_second] using h
  have htrue : new.SameCycle (.inl a) (.inr true) := by
    have h := sameCycle_step new (.inl a)
    change new.SameCycle _ (capFace face (capFlip flip a (.inl a))) at h
    simpa [capFlip_first ha] using h
  have hfirst : ¬ new.SameCycle (.inl a) (.inr false) :=
    fun h => hloop a ((capRotation_sameCycle (face := face) hi ha a (flip a)).1
      (h.trans hfalse.symm))
  have hsecond : ¬ new.SameCycle (.inl (flip a)) (.inr true) :=
    fun h => hfirst (htrue.trans h.symm |>.trans hfalse)
  change ¬ new.SameCycle x (capFlip flip a x)
  rcases x with x | b
  · by_cases hx : x = a
    · subst x
      rwa [capFlip_first ha]
    · by_cases hy : x = flip a
      · subst x
        rwa [capFlip_second]
      · rw [capFlip_other hx hy]
        exact fun h => hloop x ((capRotation_sameCycle (face := face) hi ha x (flip x)).1 h)
  · cases b
    · rw [capFlip_new_first hi ha]
      exact fun h => hfirst h.symm
    · rw [capFlip_new_second]
      exact fun h => hsecond h.symm

end Rotation

section Counts

variable [Fintype A]

/-- The cap subdivides the rotations, preserving their number of cycles. -/
theorem cycleCount_capRotation {flip face : Perm A} {a : A} (hi : Function.Involutive flip)
    (ha : flip a ≠ a) :
    cycleCount (capFace face * capFlip flip a) = cycleCount (face * flip) := by
  let old := face * flip
  let new := capFace face * capFlip flip a
  let f : Quotient (SameCycle.setoid old) → Quotient (SameCycle.setoid new) :=
    Quotient.lift (fun t : A => Quotient.mk _ (Sum.inl t))
      (fun x y h => Quotient.sound ((capRotation_sameCycle (face := face) hi ha x y).2 h))
  have hf : Function.Bijective f := ⟨by
    intro x y
    refine Quotient.inductionOn₂ x y fun x y h => ?_
    exact Quotient.sound ((capRotation_sameCycle (face := face) hi ha x y).1 (Quotient.exact h)),
    fun y => Quotient.inductionOn y (fun t => by
      rcases t with t | b
      · exact ⟨Quotient.mk _ t, rfl⟩
      · cases b
        · refine ⟨Quotient.mk _ (flip a), Quotient.sound ?_⟩
          have h := sameCycle_step new (.inl (flip a))
          change new.SameCycle (.inl (flip a)) (capFace face (capFlip flip a (.inl (flip a)))) at h
          change new.SameCycle (.inl (flip a)) (.inr false)
          simpa [capFlip_second] using h
        · refine ⟨Quotient.mk _ a, Quotient.sound ?_⟩
          have h := sameCycle_step new (.inl a)
          change new.SameCycle (.inl a) (capFace face (capFlip flip a (.inl a))) at h
          change new.SameCycle (.inl a) (.inr true)
          simpa [capFlip_first ha] using h)⟩
  rw [cycleCount_eq_card_orbits, cycleCount_eq_card_orbits]
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

private theorem sameCycle_iff_nat_pow {B : Type*} [Finite B] (p : Perm B) (x y : B) :
    p.SameCycle x y ↔ ∃ n : ℕ, (p ^ n) x = y :=
  ⟨SameCycle.exists_nat_pow_eq, fun ⟨n, h⟩ => ⟨n, by simpa only [zpow_natCast] using h⟩⟩

private theorem cycleCount_sumCongr {B : Type*} [Fintype B] [DecidableEq B] (p : Perm A)
    (q : Perm B) : cycleCount (p.sumCongr q) = cycleCount p + cycleCount q := by
  let old := p.sumCongr q
  let tag : A ⊕ B → Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hpow (n : ℕ) : old ^ n = (p ^ n).sumCongr (q ^ n) := by
    exact ((sumCongrHom A B).map_pow (p, q) n).symm
  have he (x y : A ⊕ B) : old.SameCycle x y ↔ tag x = tag y := by
    simp only [sameCycle_iff_nat_pow, hpow, Perm.sumCongr_apply]
    rcases x with x | x <;> rcases y with y | y
    · change (∃ n : ℕ, Sum.inl ((p ^ n) x) = (Sum.inl y : A ⊕ B)) ↔ _
      simp only [Sum.inl.injEq, tag, Sum.map_inl, Quotient.eq]
      exact (sameCycle_iff_nat_pow p x y).symm
    · simp [tag]
    · simp [tag]
    · change (∃ n : ℕ, Sum.inr ((q ^ n) x) = (Sum.inr y : A ⊕ B)) ↔ _
      simp only [Sum.inr.injEq, tag, Sum.map_inr, Quotient.eq]
      exact (sameCycle_iff_nat_pow q x y).symm
  let f : Quotient (SameCycle.setoid old) →
      Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q) :=
    Quotient.lift tag (fun x y h => (he x y).1 h)
  have hf : Function.Bijective f := ⟨by
    intro x y
    refine Quotient.inductionOn₂ x y fun x y h => ?_
    exact Quotient.sound ((he x y).2 h),
    fun y => by
      rcases y with y | y
      · exact Quotient.inductionOn y (fun z => ⟨Quotient.mk _ (.inl z), rfl⟩)
      · exact Quotient.inductionOn y (fun z => ⟨Quotient.mk _ (.inr z), rfl⟩)⟩
  rw [cycleCount_eq_card_orbits, cycleCount_eq_card_orbits, cycleCount_eq_card_orbits]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans Nat.card_sum

private theorem cycleCount_bool_swap : cycleCount (swap false true) = 1 := by
  have h : false ≠ true := by decide
  rw [cycleCount, (isCycle_swap h).cycleType, Multiset.sum_singleton,
    Multiset.card_singleton, card_support_swap h, Fintype.card_bool]

/-- The added face is one new face cycle. -/
theorem cycleCount_capFace (face : Perm A) : cycleCount (capFace face) = cycleCount face + 1 := by
  rw [capFace, cycleCount_sumCongr, cycleCount_bool_swap]

/-- Re-pairing the old darts with the added pair adds one edge cycle. -/
theorem cycleCount_capFlip (flip : Perm A) (a : A) :
    cycleCount (capFlip flip a) = cycleCount flip + 1 := by
  let t := swap (Sum.inl (flip a)) (Sum.inr false)
  have ht : (capFlip flip a).cycleType = (capFace flip).cycleType := by
    change (t * capFace flip * t⁻¹).cycleType = _
    exact cycleType_conj
  unfold cycleCount
  rw [ht]
  exact cycleCount_capFace flip

/-- Inserting a cap preserves the Euler characteristic of the map. -/
theorem capEdge_euler {flip face : Perm A} {a : A} (hi : Function.Involutive flip)
    (ha : flip a ≠ a)
    (he : cycleCount face + cycleCount flip + cycleCount (face * flip) = Fintype.card A + 2) :
    cycleCount (capFace face) + cycleCount (capFlip flip a) +
      cycleCount (capFace face * capFlip flip a) = Fintype.card (A ⊕ Bool) + 2 := by
  rw [cycleCount_capFace, cycleCount_capFlip, cycleCount_capRotation hi ha,
    Fintype.card_sum, Fintype.card_bool]
  omega

end Counts

end RamseyGroups.DartMap
