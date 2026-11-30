module

public import Groups.Development.DeleteEdge

@[expose] public section

namespace RamseyGroups.DartMap

open Equiv Equiv.Perm PermutationEuler

variable {A : Type*} [DecidableEq A] (face flip : Perm A) {a b : A}
variable (hab : a ≠ b) (hf : flip a = b) (hg : flip b = a)
variable (hra : (face * flip) a ≠ b) (hrb : (face * flip) b ≠ a)
variable (hi : Function.Involutive flip)

include hi

include hrb in
/-- In the face permutation, deleting an edge bypasses each boundary
occurrence by continuing after its opposite dart. -/
theorem deleteFace_apply (x : EdgeComplement a b) :
    (deleteFace face flip hab hf hg hra x).val =
      if face x.val = a then (face * flip) a
      else if face x.val = b then (face * flip) b else face x.val := by
  have ha : (face * swap a b) a = (face * flip) a := by
    rw [mul_apply, swap_apply_left, mul_apply, hf]
  have hb : (face * swap a b) b = (face * flip) b := by
    rw [mul_apply, swap_apply_right, mul_apply, hg]
  have hx : (face * swap a b) x.val = face x.val := by
    rw [mul_apply, swap_apply_of_ne_of_ne x.2.1 x.2.2]
  have hrb' : (face * swap a b) b ≠ a := by rw [hb]; exact hrb
  unfold deleteFace deleteRotation
  rw [skipped_face_mul_deleteFlip face flip hab hf hg hra hi,
    skipPair_apply _ hab _ hrb', ha, hb, hx]

end RamseyGroups.DartMap
