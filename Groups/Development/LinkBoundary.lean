module

public import Groups.Development.LabelledMapLinks

@[expose] public section

/-! Distinct star faces and the cyclic boundary that remains after the
spokes of a simple link are removed. -/

namespace RamseyGroups.MultiplicationTables.LabelledMap

open Equiv.Perm

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}
variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

theorem star_faces_distinct {d a b : A} (hd : M.Interior d)
    (ha : M.rotation.SameCycle d a) (hb : M.rotation.SameCycle d b) (hne : a ≠ b) :
    ¬ M.face.SameCycle (M.flip a) (M.flip b) := by
  intro he
  rcases (M.triangle_cycle_iff (hd a ha) _).mp he with he | he | he
  · exact hne (M.flip.injective he.symm)
  · change M.flip b = M.rotation a at he
    have hs : M.rotation.SameCycle d (M.rotation a) := sameCycle_apply_right.mpr ha
    exact M.loopless b (hb.symm.trans (he.symm ▸ hs))
  · have hs : M.flip b = M.flip (M.linkSide a) := by
      rw [linkSide, M.flip_involutive]
      exact he
    exact (M.linkSide_off_star hd ha).1 (M.flip.injective hs ▸ hb)

/-- In the face of a star corner, the first dart after the boundary
returns along the current spoke. -/
theorem face_link_boundary {d a : A} (hd : M.Interior d) (ha : M.rotation.SameCycle d a) :
    M.face (M.flip (M.linkSide a)) = M.flip a := by
  rw [linkSide, M.flip_involutive]
  exact (M.triangle (M.flip a) (hd a ha)).1

/-- Crossing the current spoke and applying the next face move reaches
the preceding link boundary dart. -/
theorem face_spoke_eq_previous_link_boundary (a : A) :
    M.face a = M.flip (M.linkSide (M.rotation.symm a)) := by
  rw [linkSide, M.flip_involutive, M.rotation.apply_symm_apply]

/-- Skipping a spoke takes the current inward-facing boundary dart to its
predecessor along the link. -/
theorem turn_across_removed_spoke {d a : A} (hd : M.Interior d)
    (ha : M.rotation.SameCycle d a) :
    M.face (M.flip (M.face (M.flip (M.linkSide a)))) =
      M.flip (M.linkSide (M.rotation.symm a)) := by
  rw [M.face_link_boundary hd ha, M.flip_involutive, M.face_spoke_eq_previous_link_boundary]

private theorem length_linkSpokes_le_two_of_rotation_square {d a : A}
    (ha : M.rotation.SameCycle d a) (h : M.rotation (M.rotation a) = a) :
    (M.linkSpokes d).length ≤ 2 := by
  have pair : ∀ {b : A}, M.rotation.SameCycle a b → b = a ∨ b = M.rotation a := by
    intro b hb
    obtain ⟨k, rfl⟩ := hb.exists_nat_pow_eq
    clear hb
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', mul_apply]
      rcases ih with h | h'
      · exact Or.inr (congrArg M.rotation h)
      · exact Or.inl ((congrArg M.rotation h').trans h)
  calc
    (M.linkSpokes d).length ≤ [a, M.rotation a].length :=
      (M.linkSpokes_nodup d).length_le_of_subset (fun b hb => by
        have hmem := pair (ha.symm.trans (M.linkSpokes_cycle hb))
        simpa using hmem)
    _ = 2 := rfl

/-- The boundary of a simple link of length at least three has no repeated
unoriented edge. A reversed repetition would force both of those spokes
to form a two-cycle of the rotation. -/
theorem linkSide_ne_flip_of_simple_link {d a b : A}
    (hd : M.Interior d) (h₃ : 3 ≤ (M.linkSpokes d).length)
    (simple : ∀ x y, M.rotation.SameCycle d x → M.rotation.SameCycle d y →
      M.rotation.SameCycle (M.flip x) (M.flip y) → x = y)
    (ha : M.rotation.SameCycle d a) (hb : M.rotation.SameCycle d b) :
    M.linkSide a ≠ M.flip (M.linkSide b) := by
  intro he
  have hstarta := M.linkSide_start hd ha
  have hstartb := M.linkSide_start hd hb
  have henda := M.linkSide_finish a
  have hendb := M.linkSide_finish b
  rw [he] at hstarta henda
  rw [M.flip_involutive] at henda
  have h₁ : a = M.rotation b :=
    simple _ _ ha (sameCycle_apply_right.mpr hb) (hstarta.trans hendb.symm)
  have h₂ : M.rotation a = b :=
    simple _ _ (sameCycle_apply_right.mpr ha) hb (henda.trans hstartb.symm)
  have hlength := M.length_linkSpokes_le_two_of_rotation_square ha
    (show M.rotation (M.rotation a) = a by rw [h₂, ← h₁])
  omega

theorem boundary_sides_disjoint {d a b : A}
    (hd : M.Interior d) (hlen : 3 ≤ (M.linkSpokes d).length)
    (simple : ∀ x y, M.rotation.SameCycle d x → M.rotation.SameCycle d y →
      M.rotation.SameCycle (M.flip x) (M.flip y) → x = y)
    (ha : M.rotation.SameCycle d a) (hb : M.rotation.SameCycle d b) (hne : a ≠ b) :
    M.linkSide a ≠ M.linkSide b ∧ M.linkSide a ≠ M.flip (M.linkSide b) :=
  ⟨M.linkSide_injective.ne hne, M.linkSide_ne_flip_of_simple_link hd hlen simple ha hb⟩

end RamseyGroups.MultiplicationTables.LabelledMap
