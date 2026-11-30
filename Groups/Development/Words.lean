module

public import Groups.Development.Tables
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace RamseyGroups.MultiplicationTables

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable (T : MultiplicationTables ι G X)

/-- One contraction of adjacent letters by a multiplication relation, in an arbitrary
word context. Its equivalence closure also allows expanding a product into two letters. -/
inductive WordStep : List X → List X → Prop
  | multiply (before suffix : List X) (i : ι) (a b : G i) :
      WordStep (before ++ [T.entry i a, T.entry i b] ++ suffix)
        (before ++ [T.entry i (a * b)] ++ suffix)

private theorem wordStep_append_right {a b : List X} (h : T.WordStep a b) (suffix : List X) :
    T.WordStep (a ++ suffix) (b ++ suffix) := by
  cases h with
  | multiply pre post i x y =>
    simpa only [List.append_assoc] using WordStep.multiply (T := T) pre (post ++ suffix) i x y

private theorem wordStep_append_left {a b : List X} (h : T.WordStep a b) (before : List X) :
    T.WordStep (before ++ a) (before ++ b) := by
  cases h with
  | multiply pre post i x y =>
    simpa only [List.append_assoc] using WordStep.multiply (T := T) (before ++ pre) post i x y

private theorem rewrites_append_right {a b : List X} (h : Relation.EqvGen T.WordStep a b)
    (suffix : List X) : Relation.EqvGen T.WordStep (a ++ suffix) (b ++ suffix) := by
  induction h with
  | rel a b h => exact .rel _ _ (T.wordStep_append_right h suffix)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem rewrites_append_left {a b : List X} (h : Relation.EqvGen T.WordStep a b)
    (before : List X) : Relation.EqvGen T.WordStep (before ++ a) (before ++ b) := by
  induction h with
  | rel a b h => exact .rel _ _ (T.wordStep_append_left h before)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private def wordLetters (a : FreeSemigroup X) : List X := a.head :: a.tail

@[simp]
private theorem wordLetters_mul (a b : FreeSemigroup X) :
    wordLetters (a * b) = wordLetters a ++ wordLetters b := rfl

private def baseWordStep (p q : FreeSemigroup X) : Prop :=
  ∃ (i : ι) (a b : G i),
    p = FreeSemigroup.of (T.entry i a) * FreeSemigroup.of (T.entry i b) ∧
    q = FreeSemigroup.of (T.entry i (a * b))

private def wordCongruence : Con (FreeSemigroup X) := conGen T.baseWordStep

private theorem rewrites_of_congruence {a b : FreeSemigroup X} (h : T.wordCongruence a b) :
    Relation.EqvGen T.WordStep (wordLetters a) (wordLetters b) := by
  change ConGen.Rel T.baseWordStep a b at h
  induction h with
  | of _ _ h =>
    obtain ⟨i, a, b, rfl, rfl⟩ := h
    exact .rel _ _ (WordStep.multiply (T := T) [] [] i a b)
  | refl => exact .refl _
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  | @mul a b c d _ _ ih₁ ih₂ =>
    rw [wordLetters_mul, wordLetters_mul]
    exact .trans _ _ _ (T.rewrites_append_right ih₁ (wordLetters c))
      (T.rewrites_append_left ih₂ (wordLetters b))

private abbrev WordQuotient := T.wordCongruence.Quotient

private def wordImage (a : FreeSemigroup X) : T.WordQuotient := a

private theorem wordImage_mul (a b : FreeSemigroup X) :
    T.wordImage (a * b) = T.wordImage a * T.wordImage b := rfl

private theorem wordImage_mul_entry (i : ι) (a b : G i) :
    T.wordImage (FreeSemigroup.of (T.entry i a)) *
        T.wordImage (FreeSemigroup.of (T.entry i b)) =
      T.wordImage (FreeSemigroup.of (T.entry i (a * b))) := by
  rw [← T.wordImage_mul]
  exact (T.wordCongruence.eq).mpr (ConGen.Rel.of _ _ ⟨i, a, b, rfl, rfl⟩)

private instance : Monoid T.WordQuotient :=
  { (inferInstance : Semigroup T.WordQuotient) with
    one := T.wordImage (FreeSemigroup.of T.identity)
    one_mul := fun q =>
      T.wordCongruence.induction_on q fun w =>
        FreeSemigroup.recOnMul
          (C := fun a => T.wordImage (FreeSemigroup.of T.identity) * T.wordImage a = T.wordImage a)
          w (fun x => by
            obtain ⟨i, a, rfl⟩ := T.covers x
            simpa only [one_mul, T.entry_one] using T.wordImage_mul_entry i 1 a)
          (fun a b ha _ => by rw [T.wordImage_mul, ← mul_assoc, ha])
    mul_one := fun q =>
      T.wordCongruence.induction_on q fun w =>
        FreeSemigroup.recOnMul
          (C := fun a => T.wordImage a * T.wordImage (FreeSemigroup.of T.identity) = T.wordImage a)
          w (fun x => by
            obtain ⟨i, a, rfl⟩ := T.covers x
            simpa only [mul_one, T.entry_one] using T.wordImage_mul_entry i a 1)
          (fun a b _ hb => by rw [T.wordImage_mul, mul_assoc, hb]) }

private noncomputable def generatorUnit (x : X) : T.WordQuotientˣ :=
  let i := (T.covers x).choose
  let a := (T.covers x).choose_spec.choose
  have ha : T.entry i a = x := (T.covers x).choose_spec.choose_spec
  { val := T.wordImage (FreeSemigroup.of x)
    inv := T.wordImage (FreeSemigroup.of (T.entry i a⁻¹))
    val_inv := by rw [← ha, T.wordImage_mul_entry, mul_inv_cancel, T.entry_one]; rfl
    inv_val := by rw [← ha, T.wordImage_mul_entry, inv_mul_cancel, T.entry_one]; rfl }

private theorem generatorUnit_entry_mul (i : ι) (a b : G i) :
    T.generatorUnit (T.entry i a) * T.generatorUnit (T.entry i b) =
      T.generatorUnit (T.entry i (a * b)) :=
  Units.ext (T.wordImage_mul_entry i a b)

private noncomputable def presentationToUnits : T.Presentation →* T.WordQuotientˣ :=
  PresentedGroup.toGroup (f := T.generatorUnit) (by
    rintro r ⟨i, a, b, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, T.generatorUnit_entry_mul, mul_inv_cancel])

/-- Equality of two presented generators has a word derivation whose only steps
are contractions or expansions in the tables. No empty-word rule is needed. -/
theorem rewrites_of_generator_eq {x y : X} (h : T.generator x = T.generator y) :
    Relation.EqvGen T.WordStep [x] [y] := by
  have hu : T.generatorUnit x = T.generatorUnit y := by
    simpa only [presentationToUnits, generator, PresentedGroup.toGroup.of] using
      congrArg T.presentationToUnits h
  have hw : T.wordImage (FreeSemigroup.of x) = T.wordImage (FreeSemigroup.of y) :=
    congrArg Units.val hu
  exact T.rewrites_of_congruence ((T.wordCongruence.eq).mp hw)


/-- Every derivation of the multiplication-table substitutions preserves the
product of the letters in the presented group. -/
theorem word_product_eq_of_rewrites {a b : List X} (h : Relation.EqvGen T.WordStep a b) :
    (a.map T.generator).prod = (b.map T.generator).prod := by
  induction h with
  | rel a b h =>
    cases h with
    | multiply before after i x y =>
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, T.generator_mul]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem generator_eq_iff_rewrites {x y : X} :
    T.generator x = T.generator y ↔ Relation.EqvGen T.WordStep [x] [y] :=
  ⟨T.rewrites_of_generator_eq, fun h => by
    simpa using T.word_product_eq_of_rewrites h⟩

end RamseyGroups.MultiplicationTables
