module

public import Groups.Development.Links

@[expose] public section

namespace RamseyGroups.MultiplicationTables

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : RamseyGroups.MultiplicationTables ι G X}

theorem difference_symm {x y : X} (h : T.SharesTable x y) :
    T.difference (h.symm T) = T.inverseLabel (T.difference h) := by
  obtain ⟨i, a, b, ha, hb⟩ := h
  have hxy : T.SharesTable x y := ⟨i, a, b, ha, hb⟩
  rw [T.difference_entry (hxy.symm T) i b a hb ha, T.difference_entry hxy i a b ha hb,
    T.inverseLabel_entry, mul_inv_rev, inv_inv]

/-- Rotate a triangular boundary to start at its second dart. -/
theorem ValidMul.rotate_face {x y z : X} (h : T.ValidMul x y (T.inverseLabel z)) :
    T.ValidMul y z (T.inverseLabel x) := by
  obtain ⟨i, a, b, ha, hb, hab⟩ := h
  have hz : T.entry i (a * b)⁻¹ = z := by
    rw [← T.inverseLabel_entry, hab, T.inverseLabel_inverseLabel]
  refine ⟨i, b, (a * b)⁻¹, hb, hz, ?_⟩
  rw [← ha, T.inverseLabel_entry]
  simp [mul_inv_rev, ← mul_assoc]

/-- Reverse every dart and traverse a triangular boundary in the opposite order. -/
theorem ValidMul.reverse_face {x y z : X} (h : T.ValidMul x y (T.inverseLabel z)) :
    T.ValidMul (T.inverseLabel y) (T.inverseLabel x) z := by
  obtain ⟨i, a, b, ha, hb, hab⟩ := h
  refine ⟨i, b⁻¹, a⁻¹, ?_, ?_, ?_⟩
  · rw [← T.inverseLabel_entry, hb]
  · rw [← T.inverseLabel_entry, ha]
  · rw [← mul_inv_rev, ← T.inverseLabel_entry, hab, T.inverseLabel_inverseLabel]

end RamseyGroups.MultiplicationTables
