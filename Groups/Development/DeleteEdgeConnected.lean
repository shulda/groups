module

public import Groups.Development.DeleteEdge
public import Groups.Development.DartSwitch

@[expose] public section

namespace RamseyGroups.DartMap

open Equiv Equiv.Perm Relation

section

variable {A : Type*} [Finite A] [DecidableEq A]

omit [DecidableEq A] in
/-- Rotating at a vertex is a composition of edge and face moves. -/
theorem reaches_of_rotation_sameCycle {flip face : Equiv.Perm A} {x y : A}
    (h : (face * flip).SameCycle x y) : Reaches flip face x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [pow_succ', mul_apply, mul_apply]
    exact .trans _ _ _ ih (.trans _ _ _ (reaches_flip flip face _) (reaches_face flip face _))

omit [Finite A] [DecidableEq A] in
private theorem reaches_of_projected_moves {B : Type*} {flip face : Equiv.Perm A}
    {flip' face' : Equiv.Perm B} (project : A → B) (hinv : Function.Involutive flip)
    (hf : ∀ z, Reaches flip' face' (project z) (project (flip z)))
    (hr : ∀ z, Reaches flip' face' (project z) (project ((face * flip) z))) {x y : A}
    (h : Reaches flip face x y) : Reaches flip' face' (project x) (project y) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact hf x
    · have hstep := hr (flip x)
      rw [mul_apply, hinv] at hstep
      exact .trans _ _ _ (hf x) hstep
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private def deletionProject {a b : A} (u v : EdgeComplement a b) (z : A) :
    EdgeComplement a b :=
  if hza : z = a then u else if hzb : z = b then v else ⟨z, hza, hzb⟩

private theorem delete_connected_of_project {face flip : Equiv.Perm A} {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hra : (face * flip) a ≠ b)
    (hinv : Function.Involutive flip) (u v : EdgeComplement a b)
    (huv : Reaches (deleteFlip flip hf hg) (deleteFace face flip hab hf hg hra) u v)
    (hrot : ∀ z, (deleteRotation face flip hab hra).SameCycle
      (deletionProject u v z) (deletionProject u v ((face * flip) z)))
    (hconnected : ∀ x y, Reaches flip face x y) (x y : EdgeComplement a b) :
    Reaches (deleteFlip flip hf hg) (deleteFace face flip hab hf hg hra) x y := by
  let flip' := deleteFlip flip hf hg
  let face' := deleteFace face flip hab hf hg hra
  have hrotstep (z : A) : Reaches flip' face' (deletionProject u v z)
      (deletionProject u v ((face * flip) z)) := by
    apply reaches_of_rotation_sameCycle
    change (deleteFace face flip hab hf hg hra * deleteFlip flip hf hg).SameCycle _ _
    rw [deleteFace_mul_deleteFlip face flip hab hf hg hra hinv]
    exact hrot z
  have hflipstep (z : A) : Reaches flip' face' (deletionProject u v z)
      (deletionProject u v (flip z)) := by
    by_cases hza : z = a
    · subst z
      simpa [deletionProject, hab.symm, hf] using huv
    by_cases hzb : z = b
    · subst z
      have huv' : Reaches flip' face' v u := .symm _ _ huv
      simpa [deletionProject, hab.symm, hg] using huv'
    · have hfa : flip z ≠ a := fun e => hzb (flip.injective (e.trans hg.symm))
      have hfb : flip z ≠ b := fun e => hza (flip.injective (e.trans hf.symm))
      have he : deletionProject u v (flip z) = flip' (deletionProject u v z) := by
        apply Subtype.ext
        simp only [deletionProject, dite_eq_right hfa, dite_eq_right hfb, dite_eq_right hza,
          dite_eq_right hzb, flip', deleteFlip_apply]
      rw [he]
      exact reaches_flip flip' face' _
  have h := reaches_of_projected_moves (deletionProject u v) hinv hflipstep hrotstep
    (hconnected x.val y.val)
  simpa only [deletionProject, dite_eq_right x.2.1, dite_eq_right x.2.2, dite_eq_right y.2.1,
    dite_eq_right y.2.2, Subtype.coe_eta] using h

/-- An edge joining distinct faces can be deleted without disconnecting the remaining darts. -/
theorem delete_connected_of_distinct (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a)
    (hra : (face * flip) a ≠ b) (hrb : (face * flip) b ≠ a)
    (hinv : Function.Involutive flip) (hfaces : ¬ face.SameCycle a b)
    (ha : (face * flip) a ≠ a) (hb : (face * flip) b ≠ b)
    (hconnected : ∀ x y, Reaches flip face x y) (x y : EdgeComplement a b) :
    Reaches (deleteFlip flip hf hg) (deleteFace face flip hab hf hg hra) x y := by
  let r := face * flip
  let u : EdgeComplement a b := ⟨r a, ha, hra⟩
  let v : EdgeComplement a b := ⟨r b, hrb, hb⟩
  let flip' := deleteFlip flip hf hg
  let face' := deleteFace face flip hab hf hg hra
  let project := deletionProject u v
  have huv : Reaches flip' face' u v := by
    change Reaches flip' (skipPair r hab hra * flip') u v
    rw [skipped_face_mul_deleteFlip face flip hab hf hg hra hinv]
    apply reaches_of_face_sameCycle
    apply (sameCycle_skipPair_iff _ hab _ u v).2
    have hc := PermutationEuler.sameCycle_mul_swap_of_not_sameCycle face hfaces
    rw [← sameCycle_apply_left, ← sameCycle_apply_right] at hc
    simpa only [u, v, r, mul_apply, swap_apply_left, swap_apply_right, hf, hg] using hc
  have project_preserves_rotation (z : A) : r.SameCycle z (project z).val := by
    by_cases hza : z = a
    · subst z
      simpa [project, deletionProject, u] using
        (sameCycle_apply_right.mpr SameCycle.rfl : r.SameCycle a (r a))
    by_cases hzb : z = b
    · subst z
      simpa [project, deletionProject, hab.symm, v] using
        (sameCycle_apply_right.mpr SameCycle.rfl : r.SameCycle b (r b))
    · simp [project, deletionProject, hza, hzb, SameCycle.rfl]
  apply delete_connected_of_project hab hf hg hra hinv u v huv _ hconnected x y
  intro z
  exact (sameCycle_skipPair_iff r hab hra _ _).2
    ((project_preserves_rotation z).symm.trans
      (sameCycle_apply_right.mpr SameCycle.rfl |>.trans (project_preserves_rotation (r z))))

/-- Deleting a leaf edge leaves the surviving darts connected. -/
theorem delete_connected_of_leaf (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a)
    (hra : (face * flip) a ≠ b) (hrb : (face * flip) b ≠ a)
    (hinv : Function.Involutive flip) (ha : (face * flip) a = a) (hb : (face * flip) b ≠ b)
    (hconnected : ∀ x y, Reaches flip face x y) (x y : EdgeComplement a b) :
    Reaches (deleteFlip flip hf hg) (deleteFace face flip hab hf hg hra) x y := by
  let r := face * flip
  let u : EdgeComplement a b := ⟨r b, hrb, hb⟩
  let project := deletionProject u u
  have hproject (z : A) (hz : z ≠ a) : r.SameCycle z (project z).val := by
    by_cases hzb : z = b
    · subst z
      simpa [project, deletionProject, hz, u] using
        (sameCycle_apply_right.mpr SameCycle.rfl : r.SameCycle b (r b))
    · simp [project, deletionProject, hz, hzb, SameCycle.rfl]
  apply delete_connected_of_project hab hf hg hra hinv u u (.refl _) _ hconnected x y
  intro z
  by_cases hza : z = a
  · subst z
    change (skipPair r hab hra).SameCycle (project a) (project (r a))
    rw [ha]
  · have hnext : r z ≠ a := fun he => hza (r.injective (he.trans ha.symm))
    exact (sameCycle_skipPair_iff r hab hra _ _).2
      ((hproject z hza).symm.trans
        (sameCycle_apply_right.mpr SameCycle.rfl |>.trans (hproject (r z) hnext)))

/-- The deletion preserves the distinct endpoints of each surviving edge. -/
theorem delete_loopless (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hra : (face * flip) a ≠ b)
    (hinv : Function.Involutive flip) (hloopless : ∀ z, ¬ (face * flip).SameCycle z (flip z))
    (x : EdgeComplement a b) :
    ¬ (deleteFace face flip hab hf hg hra * deleteFlip flip hf hg).SameCycle
      x (deleteFlip flip hf hg x) := by
  rw [deleteFace_mul_deleteFlip face flip hab hf hg hra hinv, deleteRotation, sameCycle_skipPair_iff,
    deleteFlip_apply]
  exact hloopless x.val

end

section

open PermutationEuler

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The remaining dart set has two fewer elements. -/
theorem card_edgeComplement_add_two {a b : A} (hab : a ≠ b) :
    Fintype.card (EdgeComplement a b) + 2 = Fintype.card A := by
  let p : A → Prop := fun z => z = a ∨ z = b
  have hp : Fintype.card {z // p z} = 2 := by
    rw [Fintype.card_of_subtype ({a, b} : Finset A) (by simp [p]), Finset.card_pair hab]
  have he : EdgeComplement a b ≃ {z // ¬ p z} := Equiv.subtypeEquivRight (by simp [p])
  have hcard := Fintype.card_congr he
  rw [Fintype.card_subtype_compl, hp] at hcard
  have hle : Fintype.card {z // p z} ≤ Fintype.card A := Fintype.card_subtype_le _
  omega

/-- Deleting an edge between distinct faces or deleting a leaf preserves Euler equality. -/
theorem delete_spherical (face flip : Equiv.Perm A) {a b : A}
    (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a) (hra : (face * flip) a ≠ b)
    (hinv : Function.Involutive flip) (hb : (face * flip) b ≠ b)
    (hcase : ((face * flip) a ≠ a ∧ ¬ face.SameCycle a b) ∨ (face * flip) a = a)
    (he : cycleCount flip + cycleCount face + cycleCount (face * flip) = Fintype.card A + 2) :
    cycleCount (deleteFlip flip hf hg) + cycleCount (deleteFace face flip hab hf hg hra) +
      cycleCount (deleteFace face flip hab hf hg hra * deleteFlip flip hf hg) =
        Fintype.card (EdgeComplement a b) + 2 := by
  have hcard := card_edgeComplement_add_two hab
  have hflip := cycleCount_deleteFlip flip hab hf hg
  have hrot := cycleCount_skipPair (face * flip) hab hra
  rw [deleteFace_mul_deleteFlip face flip hab hf hg hra hinv, deleteRotation]
  rcases hcase with ⟨ha, hfaces⟩ | ha
  · have hface := cycleCount_deleteFace_of_distinct face flip hab hf hg hra hinv hfaces ha hb
    rw [ite_eq_right ha, ite_eq_right hb] at hrot
    omega
  · have hface := cycleCount_deleteFace_of_leaf face flip hab hf hg hra hinv ha hb
    rw [ite_eq_left ha, ite_eq_right hb] at hrot
    omega

end

end RamseyGroups.DartMap
