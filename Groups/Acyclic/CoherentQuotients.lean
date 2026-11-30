module

public import Groups.Acyclic.Grouping
public import Groups.Acyclic.CayleyChain
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FiniteIndexNormalSubgroup

public section

/-!
# Coherent finite quotients on the subalphabets

All kernels live in the free group on one fixed alphabet. Passing to a
smaller alphabet kills the missing letters, and reflects all relations
on the letters that it retains. This formulation makes the induction
independent of how the finite quotient at each stage is constructed.
-/

namespace RamseyGroups.AcyclicQuotients

open scoped Pointwise

universe u

variable {I : Type u}

/-- The free subgroup of words supported by a given alphabet. -/
abbrev words (S : Set I) := alphabetSubgroup FreeGroup.of S

/-- Erase every letter outside the selected alphabet. -/
noncomputable def cut (E : Set I) : FreeGroup I →* FreeGroup I := by
  classical
  exact FreeGroup.lift fun a => if a ∈ E then FreeGroup.of a else 1

theorem cut_of_mem {E : Set I} {a : I} (ha : a ∈ E) :
    cut E (FreeGroup.of a) = FreeGroup.of a := by
  classical
  simp [cut, ha]

theorem cut_of_notMem {E : Set I} {a : I} (ha : a ∉ E) :
    cut E (FreeGroup.of a) = 1 := by
  classical
  simp [cut, ha]

theorem cut_mem {D E : Set I} {w : FreeGroup I} (hw : w ∈ words D) :
    cut E w ∈ words (D ∩ E) :=
  alphabetSubgroup_map_le (cut E)
    (fun _ ha => cut_of_mem ha) (fun _ ha => cut_of_notMem ha)
    (Subgroup.mem_map_of_mem _ hw)

theorem cut_mem_words (E : Set I) (w : FreeGroup I) : cut E w ∈ words E := by
  have hw : w ∈ words (Set.univ : Set I) := by
    change w ∈ Subgroup.closure (FreeGroup.of '' Set.univ)
    rw [Set.image_univ, FreeGroup.closure_range_of]
    exact Subgroup.mem_top _
  simpa only [Set.univ_inter] using cut_mem (E := E) hw

/-- A finite quotient in which the unused letters are trivial and the
used letters are nontrivial involutions. -/
structure WordQuotient (S : Finset I) where
  kernel : FiniteIndexNormalSubgroup (FreeGroup I)
  omitted : ∀ a ∉ S, FreeGroup.of a ∈ kernel.toSubgroup
  retained : ∀ a ∈ S, FreeGroup.of a ∉ kernel.toSubgroup
  involutions : ∀ a, FreeGroup.of a * FreeGroup.of a ∈ kernel.toSubgroup

namespace WordQuotient

variable {S T : Finset I}

abbrev GroupOf (Q : WordQuotient S) := FreeGroup I ⧸ Q.kernel.toSubgroup

instance (Q : WordQuotient S) : Finite Q.GroupOf := inferInstance

abbrev eval (Q : WordQuotient S) : FreeGroup I →* Q.GroupOf :=
  QuotientGroup.mk' Q.kernel.toSubgroup

@[expose] def letter (Q : WordQuotient S) (a : I) : Q.GroupOf := Q.eval (FreeGroup.of a)

theorem eval_eq_one (Q : WordQuotient S) (w : FreeGroup I) :
    Q.eval w = 1 ↔ w ∈ Q.kernel.toSubgroup :=
  QuotientGroup.eq_one_iff w

theorem square_letter (Q : WordQuotient S) (a : I) : Q.letter a * Q.letter a = 1 := by
  change Q.eval (FreeGroup.of a) * Q.eval (FreeGroup.of a) = 1
  rw [← map_mul]
  exact (Q.eval_eq_one _).mpr (Q.involutions a)

theorem letter_eq_one (Q : WordQuotient S) {a : I} (h : a ∉ S) : Q.letter a = 1 :=
  (Q.eval_eq_one _).mpr (Q.omitted a h)

theorem letter_ne_one (Q : WordQuotient S) {a : I} (h : a ∈ S) : Q.letter a ≠ 1 :=
  fun he => Q.retained a h ((Q.eval_eq_one _).mp he)

theorem words_map (Q : WordQuotient S) (D : Set I) :
    (words D).map Q.eval = alphabetSubgroup Q.letter D := by
  unfold words alphabetSubgroup letter
  rw [MonoidHom.map_closure, Set.image_image]

theorem generates (Q : WordQuotient S) : alphabetSubgroup Q.letter Set.univ = ⊤ := by
  rw [← Q.words_map]
  have hw : words (Set.univ : Set I) = ⊤ := by
    rw [words, alphabetSubgroup, Set.image_univ]
    exact FreeGroup.closure_range_of I
  rw [hw, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]

/-- For a smaller alphabet, both relevant kernels agree on its words. -/
structure Coherent (A : WordQuotient T) (B : WordQuotient S) : Prop where
  kernel_le : B.kernel.toSubgroup ≤ A.kernel.toSubgroup
  reflects : ∀ w ∈ words (↑T : Set I), A.eval w = 1 → B.eval w = 1

theorem Coherent.refl (A : WordQuotient S) : A.Coherent A :=
  ⟨le_rfl, fun _ _ h => h⟩

/-- Quotient projection from a larger alphabet to a smaller one. -/
def Coherent.project {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B) :
    B.GroupOf →* A.GroupOf :=
  QuotientGroup.lift B.kernel.toSubgroup A.eval (fun _ hw =>
    (A.eval_eq_one _).mpr (h.kernel_le hw))

theorem Coherent.project_eval {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B)
    (w : FreeGroup I) : h.project (B.eval w) = A.eval w := by
  unfold Coherent.project
  exact QuotientGroup.lift_mk' _ _ _

theorem eval_cut (Q : WordQuotient S) (w : FreeGroup I) :
    Q.eval (cut (↑S : Set I) w) = Q.eval w := by
  have he : Q.eval.comp (cut (↑S : Set I)) = Q.eval := by
    apply (FreeGroup.lift (α := I) (β := Q.GroupOf)).symm.injective
    funext a
    change Q.eval (cut (↑S : Set I) (FreeGroup.of a)) = Q.letter a
    by_cases ha : a ∈ S
    · rw [cut_of_mem ha]
      rfl
    · rw [cut_of_notMem ha, map_one, Q.letter_eq_one ha]
  exact DFunLike.congr_fun he w

/-- Evaluation in the larger quotient of a word in the smaller alphabet
depends only on its evaluation in the smaller quotient. -/
noncomputable def Coherent.include {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B) :
    A.GroupOf →* B.GroupOf := by
  apply QuotientGroup.lift A.kernel.toSubgroup (B.eval.comp (cut (↑T : Set I)))
  intro w hw
  change B.eval (cut (↑T : Set I) w) = 1
  apply h.reflects _ (cut_mem_words (↑T : Set I) w)
  rw [A.eval_cut]
  exact (A.eval_eq_one w).mpr hw

theorem Coherent.include_eval {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B)
    (w : FreeGroup I) : h.include (A.eval w) = B.eval (cut (↑T : Set I) w) := by
  unfold Coherent.include
  exact QuotientGroup.lift_mk' _ _ _

theorem Coherent.project_include {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B)
    (a : A.GroupOf) : h.project (h.include a) = a := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective A.kernel.toSubgroup a
  rw [h.include_eval, h.project_eval, A.eval_cut]

theorem Coherent.include_injective {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B) :
    Function.Injective h.include :=
  Function.LeftInverse.injective h.project_include

theorem Coherent.include_letter {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B)
    {a : I} (ha : a ∈ T) : h.include (A.letter a) = B.letter a := by
  change h.include (A.eval (FreeGroup.of a)) = B.eval (FreeGroup.of a)
  rw [h.include_eval, cut_of_mem ha]

theorem Coherent.include_range {A : WordQuotient T} {B : WordQuotient S}
    (h : A.Coherent B) :
    h.include.range = alphabetSubgroup B.letter (↑T : Set I) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective A.kernel.toSubgroup x
    rw [h.include_eval, ← B.words_map]
    exact Subgroup.mem_map_of_mem _ (cut_mem_words (↑T : Set I) w)
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨A.letter a, h.include_letter ha⟩

theorem Coherent.card_subgroup {A : WordQuotient T} {B : WordQuotient S}
    (h : A.Coherent B) :
    Nat.card (alphabetSubgroup B.letter (↑T : Set I)) = Nat.card A.GroupOf := by
  rw [← h.include_range]
  exact Nat.card_congr (Equiv.ofInjective _ h.include_injective).symm

/-- Exact generator deletion in the larger group. -/
noncomputable def Coherent.retract {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B) :
    B.GroupOf →* B.GroupOf :=
  h.include.comp h.project

theorem Coherent.retract_letter {A : WordQuotient T} {B : WordQuotient S} (h : A.Coherent B)
    {a : I} (ha : a ∈ T) : h.retract (B.letter a) = B.letter a := by
  change h.include (h.project (B.eval (FreeGroup.of a))) = B.eval (FreeGroup.of a)
  rw [h.project_eval, h.include_eval, cut_of_mem ha]

theorem Coherent.retract_letter_eq_one {A : WordQuotient T} {B : WordQuotient S}
    (h : A.Coherent B) {a : I} (ha : a ∉ T) : h.retract (B.letter a) = 1 := by
  change h.include (h.project (B.eval (FreeGroup.of a))) = 1
  rw [h.project_eval, h.include_eval, cut_of_notMem ha, map_one]

end WordQuotient

/-- Every separated chain of proper Cayley blocks models the quotient's
relations. This invariant is preserved alongside acyclicity. -/
@[expose] def WordQuotient.ModelsChains {S : Finset I} (Q : WordQuotient S) (d : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ d → ∀ (D : Fin n → Set I) (anchor : Fin n → Q.GroupOf),
    (∀ i, D i ⊂ (↑S : Set I)) →
    ∀ (separated : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      ¬∃ x : Q.GroupOf, x ∈ anchor i • (alphabetSubgroup Q.letter (D i) : Set Q.GroupOf) ∧
        x ∈ anchor j • (alphabetSubgroup Q.letter (D j) : Set Q.GroupOf) ∧
        x ∈ anchor k • (alphabetSubgroup Q.letter (D k) : Set Q.GroupOf)),
    ∀ w, Q.eval w = 1 →
      CayleyChain.representation Q.letter D anchor separated Q.square_letter w = 1

/-- The quotient also satisfies the short-coset-cycle condition. -/
structure AcyclicWordQuotient (d : ℕ) (S : Finset I) extends WordQuotient S where
  contracts : ContractsTrivialWords (alphabetSubgroup toWordQuotient.letter) d
  models_chains : toWordQuotient.ModelsChains d

/-- All proper subalphabets of a fixed alphabet. -/
abbrev Proper (S : Finset I) := {T : Finset I // T ⊂ S}

/-- The recursive step only takes the earlier data for proper subalphabets. -/
@[expose] def HasCoherentExtensions (I : Type u) (d : ℕ) : Prop :=
  ∀ (S : Finset I) (old : (T : Proper S) → AcyclicWordQuotient d T.val),
    (∀ T U : Proper S, T.val ⊆ U.val →
      (old T).toWordQuotient.Coherent (old U).toWordQuotient) →
    ∃ B : AcyclicWordQuotient d S,
      ∀ T : Proper S, (old T).toWordQuotient.Coherent B.toWordQuotient

/-- Apply the local construction to all alphabets of each cardinality in
turn, keeping the previous quotients literally unchanged. -/
theorem exists_coherent_family (d : ℕ) (step : HasCoherentExtensions I d) (N : ℕ) :
    ∃ F : (S : Finset I) → S.card ≤ N → AcyclicWordQuotient d S,
      ∀ (S T : Finset I) (hS : S.card ≤ N) (hT : T.card ≤ N), S ⊆ T →
        (F S hS).toWordQuotient.Coherent (F T hT).toWordQuotient := by
  classical
  induction N with
  | zero =>
      let old (T : Proper (∅ : Finset I)) : AcyclicWordQuotient d T.val :=
        False.elim (by have hh := Finset.card_lt_card T.property; simp at hh)
      obtain ⟨A, _⟩ := step ∅ old (fun T => False.elim
        (by have hh := Finset.card_lt_card T.property; simp at hh))
      have empty (S : Finset I) (hS : S.card ≤ 0) : S = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      refine ⟨fun S hS => (empty S hS).symm ▸ A, ?_⟩
      intro S T hS hT _
      have hSe := empty S hS
      have hTe := empty T hT
      subst S
      subst T
      exact WordQuotient.Coherent.refl _
  | succ N ih =>
      obtain ⟨F, hF⟩ := ih
      have smaller (S : Finset I) (hS : S.card ≤ N + 1) (T : Proper S) :
          T.val.card ≤ N := by
        have ht := Finset.card_lt_card T.property
        omega
      have extend (S : Finset I) (hS : S.card ≤ N + 1) :
          ∃ B : AcyclicWordQuotient d S,
            ∀ T : Proper S, (F T.val (smaller S hS T)).toWordQuotient.Coherent
              B.toWordQuotient :=
        step S (fun T => F T.val (smaller S hS T))
          (fun T U h => hF T.val U.val _ _ h)
      choose G hG using extend
      refine ⟨fun S hS => if h : S.card ≤ N then F S h else G S hS, ?_⟩
      intro S T hS hT h
      by_cases he : S = T
      · subst T
        exact WordQuotient.Coherent.refl _
      have hh : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨h, he⟩
      have hSn : S.card ≤ N := smaller T hT ⟨S, hh⟩
      by_cases hTn : T.card ≤ N
      · simpa only [dite_eq_left hSn, dite_eq_left hTn] using hF S T hSn hTn h
      · simpa only [dite_eq_left hSn, dite_eq_right hTn] using hG T hT ⟨S, hh⟩

/-- Once a single extension has been constructed, the quotients for all
subsets of a finite alphabet give the required group and deletion maps. -/
theorem finiteAcyclicAlphabet_of_coherentExtensions (d : ℕ)
    (step : ∀ (I : Type u) [Finite I], HasCoherentExtensions I d) :
    FiniteAcyclicAlphabet.{u} d := by
  intro I _
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset I := Finset.univ
  obtain ⟨F, hF⟩ := exists_coherent_family d (step I) S.card
  let Q := F S le_rfl
  refine ⟨Q.toWordQuotient.GroupOf, inferInstance, inferInstance, Q.toWordQuotient.letter,
    Q.toWordQuotient.generates, fun a => Q.toWordQuotient.letter_ne_one (Finset.mem_univ _),
    ?_, Q.contracts⟩
  intro E
  let T : Finset I := S.filter fun a => a ∈ E
  have hTS : T ⊆ S := Finset.filter_subset _ _
  let h := hF T S (Finset.card_le_card hTS) le_rfl hTS
  have hE (a : I) : a ∈ T ↔ a ∈ E := by simp [T, S]
  exact ⟨h.retract, fun a ha => h.retract_letter ((hE a).mpr ha),
    fun a ha => h.retract_letter_eq_one (fun ht => ha ((hE a).mp ht))⟩

end RamseyGroups.AcyclicQuotients
