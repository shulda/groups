module

public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace RamseyGroups

universe u v w

/-- A cover of a set by group tables with a common identity. Compatibility says
that the intersection of two tables is a subgroup of both with the same operations. -/
structure MultiplicationTables (ι : Type v) (G : ι → Type w)
    [∀ i, Group (G i)] (X : Type u) where
  entry : ∀ i, G i ↪ X
  identity : X
  entry_one : ∀ i, entry i 1 = identity
  covers : ∀ x, ∃ i a, entry i a = x
  mul_compatible : ∀ (i j) (a b : G i) (a' b' : G j),
    entry i a = entry j a' → entry i b = entry j b' →
    entry i (a * b) = entry j (a' * b')
  inv_compatible : ∀ (i j) (a : G i) (a' : G j),
    entry i a = entry j a' → entry i a⁻¹ = entry j a'⁻¹

namespace MultiplicationTables

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable (T : MultiplicationTables ι G X)

/-- The relators identify the word for a product with the entry for that product. -/
def relators : Set (FreeGroup X) :=
  {r | ∃ (i : ι) (a b : G i),
    r = FreeGroup.of (T.entry i a) * FreeGroup.of (T.entry i b) *
      (FreeGroup.of (T.entry i (a * b)))⁻¹}

abbrev Presentation := PresentedGroup T.relators

/-- The canonical image of an entry in the presentation of all tables. -/
def generator (x : X) : T.Presentation := PresentedGroup.of x

theorem generator_mul (i : ι) (a b : G i) :
    T.generator (T.entry i a) * T.generator (T.entry i b) =
      T.generator (T.entry i (a * b)) := by
  change PresentedGroup.mk T.relators (FreeGroup.of (T.entry i a)) *
      PresentedGroup.mk T.relators (FreeGroup.of (T.entry i b)) =
    PresentedGroup.mk T.relators (FreeGroup.of (T.entry i (a * b)))
  rw [← map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨i, a, b, rfl⟩

@[simp]
theorem generator_identity : T.generator T.identity = 1 := by
  obtain ⟨i, _, _⟩ := T.covers T.identity
  have h := T.generator_mul i 1 1
  simp only [one_mul, T.entry_one] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- Each table maps to the presentation by sending its elements to their entries. -/
def tableHom (i : ι) : G i →* T.Presentation where
  toFun a := T.generator (T.entry i a)
  map_one' := by rw [T.entry_one, T.generator_identity]
  map_mul' a b := (T.generator_mul i a b).symm

@[simp]
theorem tableHom_apply (i : ι) (a : G i) :
    T.tableHom i a = T.generator (T.entry i a) := rfl

theorem tableHom_injective (h : Function.Injective T.generator) (i : ι) :
    Function.Injective (T.tableHom i) :=
  h.comp (T.entry i).injective

theorem range_tableHom_inter (h : Function.Injective T.generator) (i j : ι) :
    Set.range (T.tableHom i) ∩ Set.range (T.tableHom j) =
      T.generator '' (Set.range (T.entry i) ∩ Set.range (T.entry j)) := by
  ext d
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨T.entry i a, ⟨⟨a, rfl⟩, ⟨b, h (hb.trans ha.symm)⟩⟩, ha⟩
  · rintro ⟨x, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
    exact ⟨⟨a, congrArg T.generator ha⟩, ⟨b, congrArg T.generator hb⟩⟩

/-- A multiplication relation witnessed by a single table. -/
def ValidMul (x y z : X) : Prop :=
  ∃ (i : ι) (a b : G i), T.entry i a = x ∧ T.entry i b = y ∧ T.entry i (a * b) = z

theorem ValidMul.generator_eq {x y z : X} (h : T.ValidMul x y z) :
    T.generator x * T.generator y = T.generator z := by
  obtain ⟨i, a, b, rfl, rfl, rfl⟩ := h
  exact T.generator_mul i a b

/-- The reflexive version of Gaifman adjacency. -/
def SharesTable (x y : X) : Prop :=
  ∃ (i : ι) (a b : G i), T.entry i a = x ∧ T.entry i b = y

theorem sharesTable_refl (x : X) : T.SharesTable x x := by
  obtain ⟨i, a, ha⟩ := T.covers x
  exact ⟨i, a, a, ha, ha⟩

theorem SharesTable.symm {x y : X} (h : T.SharesTable x y) :
    T.SharesTable y x := by
  obtain ⟨i, a, b, ha, hb⟩ := h
  exact ⟨i, b, a, hb, ha⟩

/-- The label of the edge going from the endpoint of the first spoke to the endpoint
of the second spoke. The choice of table does not affect the value. -/
noncomputable def difference {x y : X} (h : T.SharesTable x y) : X :=
  T.entry h.choose (h.choose_spec.choose⁻¹ * h.choose_spec.choose_spec.choose)

theorem difference_entry {x y : X} (h : T.SharesTable x y)
    (i : ι) (a b : G i) (ha : T.entry i a = x) (hb : T.entry i b = y) :
    T.difference h = T.entry i (a⁻¹ * b) := by
  exact T.mul_compatible _ _ _ _ _ _
    (T.inv_compatible _ _ _ _ (h.choose_spec.choose_spec.choose_spec.1.trans ha.symm))
    (h.choose_spec.choose_spec.choose_spec.2.trans hb.symm)

theorem difference_self {x : X} (h : T.SharesTable x x) :
    T.difference h = T.identity := by
  obtain ⟨i, a, ha⟩ := T.covers x
  rw [T.difference_entry h i a a ha ha, inv_mul_cancel, T.entry_one]

/-- Every clique on at most three entries lies in one table. Equality of some of
the entries is allowed, as in the link of a labelled disk. -/
def TrianglesCovered : Prop :=
  ∀ ⦃x y z : X⦄, T.SharesTable x y → T.SharesTable y z → T.SharesTable x z →
    ∃ (i : ι) (a b c : G i), T.entry i a = x ∧ T.entry i b = y ∧ T.entry i c = z

theorem trianglesCovered_of_distinct
    (h : ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      T.SharesTable x y → T.SharesTable y z → T.SharesTable x z →
      ∃ (i : ι) (a b c : G i), T.entry i a = x ∧ T.entry i b = y ∧ T.entry i c = z) :
    T.TrianglesCovered := by
  intro x y z hxy hyz hxz
  by_cases e₁ : x = y
  · subst y
    obtain ⟨i, a, b, ha, hb⟩ := hxz
    exact ⟨i, a, a, b, ha, ha, hb⟩
  by_cases e₂ : y = z
  · subst z
    obtain ⟨i, a, b, ha, hb⟩ := hxy
    exact ⟨i, a, b, b, ha, hb, hb⟩
  by_cases e₃ : x = z
  · subst z
    obtain ⟨i, a, b, ha, hb⟩ := hxy
    exact ⟨i, a, b, a, ha, hb, ha⟩
  exact h e₁ e₂ e₃ hxy hyz hxz

theorem difference_triangle (h : T.TrianglesCovered) {x y z : X}
    (hxy : T.SharesTable x y) (hyz : T.SharesTable y z) (hxz : T.SharesTable x z) :
    T.ValidMul (T.difference hxy) (T.difference hyz) (T.difference hxz) := by
  obtain ⟨i, a, b, c, ha, hb, hc⟩ := h hxy hyz hxz
  refine ⟨i, a⁻¹ * b, b⁻¹ * c, (T.difference_entry hxy i a b ha hb).symm,
    (T.difference_entry hyz i b c hb hc).symm, ?_⟩
  rw [T.difference_entry hxz i a c ha hc, mul_assoc, ← mul_assoc b, mul_inv_cancel, one_mul]

end MultiplicationTables
end RamseyGroups
