module

public import Groups.Acyclic.CoherentQuotients
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Basic.Finite.Prod

public section

/-!
# A universal bounded permutation model

There are finitely many permutations of a bounded finite set. Evaluate
words simultaneously in all actions which respect the prescribed earlier
relations. A word detected by any such action remains nontrivial in the
resulting finite quotient.
-/

namespace RamseyGroups.AcyclicQuotients

universe u v

variable {I : Type u} {S : Finset I} {d : ℕ}

variable (old : (T : Proper S) → AcyclicWordQuotient d T.val)

/-- Every action preserves the earlier relations on their supporting
subalphabets. Outside the current alphabet it is trivial. -/
structure Admissible {X : Type v} (ρ : FreeGroup I →* Equiv.Perm X) : Prop where
  omitted : ∀ a ∉ S, ρ (FreeGroup.of a) = 1
  square : ∀ a, ρ (FreeGroup.of a * FreeGroup.of a) = 1
  earlier : ∀ T : Proper S, ∀ w ∈ words (↑T.val : Set I),
    (old T).toWordQuotient.eval w = 1 → ρ w = 1

theorem Admissible.comp {X Y : Type*} {ρ : FreeGroup I →* Equiv.Perm X}
    (hρ : Admissible old ρ) (f : Equiv.Perm X →* Equiv.Perm Y) :
    Admissible old (f.comp ρ) := by
  constructor
  · intro a ha
    change f (ρ (FreeGroup.of a)) = 1
    rw [hρ.omitted a ha, map_one]
  · intro a
    change f (ρ (FreeGroup.of a * FreeGroup.of a)) = 1
    rw [hρ.square a, map_one]
  · intro T w hw h
    change f (ρ w) = 1
    rw [hρ.earlier T w hw h, map_one]

/-- All admissible actions on the same bounded state set. -/
abbrev Models (b : ℕ) :=
  {ρ : FreeGroup I →* Equiv.Perm (Fin b) // Admissible old ρ}

instance [Finite I] (b : ℕ) : Finite (Models old b) := by
  apply Finite.of_injective
    (fun ρ : Models old b => (FreeGroup.lift (α := I) (β := Equiv.Perm (Fin b))).symm ρ.val)
  intro p q hpq
  exact Subtype.ext (Equiv.symm _ |>.injective hpq)

def simultaneous (b : ℕ) : FreeGroup I →* (Models old b → Equiv.Perm (Fin b)) where
  toFun w ρ := ρ.val w
  map_one' := funext fun ρ => map_one ρ.val
  map_mul' w w' := funext fun ρ => map_mul ρ.val w w'

/-- A bounded admissible action detects the same word on the fixed state
set after embedding its carrier and fixing the added points. -/
theorem exists_model_detecting {b : ℕ} {X : Type v} [Finite X]
    (hX : Nat.card X ≤ b) {ρ : FreeGroup I →* Equiv.Perm X} (hρ : Admissible old ρ)
    {w : FreeGroup I} (hw : ρ w ≠ 1) :
    ∃ p : Models old b, p.val w ≠ 1 := by
  classical
  let e : X ↪ Fin b := (Finite.equivFin X).toEmbedding.trans (Fin.castLEEmb hX)
  let f := Equiv.Perm.viaEmbeddingHom e
  refine ⟨⟨f.comp ρ, Admissible.comp old hρ f⟩, ?_⟩
  intro he
  apply hw
  apply Equiv.Perm.viaEmbeddingHom_injective e
  exact he.trans f.map_one.symm

/-- The kernel of the simultaneous action is a finite-index subgroup. -/
def simultaneousKernel [Finite I] (b : ℕ) :
    FiniteIndexNormalSubgroup (FreeGroup I) :=
  FiniteIndexNormalSubgroup.ofSubgroup (simultaneous old b).ker

theorem simultaneousKernel_iff [Finite I] (b : ℕ) (w : FreeGroup I) :
    w ∈ (simultaneousKernel old b).toSubgroup ↔ ∀ m : Models old b, m.val w = 1 := by
  change simultaneous old b w = 1 ↔ _
  exact ⟨fun h m => congrFun h m, fun h => funext h⟩

/-- A detector for each retained letter is enough to turn the simultaneous
kernel into a word quotient. -/
noncomputable def universal [Finite I] (b : ℕ)
    (detectLetters : ∀ a ∈ S, ∃ ρ : Models old b, ρ.val (FreeGroup.of a) ≠ 1) :
    WordQuotient S where
  kernel := simultaneousKernel old b
  omitted a ha := (simultaneousKernel_iff old b _).mpr fun m => m.property.omitted a ha
  retained a ha := by
    obtain ⟨m, hm⟩ := detectLetters a ha
    exact fun h => hm ((simultaneousKernel_iff old b _).mp h m)
  involutions a := (simultaneousKernel_iff old b _).mpr fun m => m.property.square a

/-- Every bounded admissible witness remains a detector in the universal
quotient. -/
theorem universal_detects [Finite I] {b : ℕ} (detectLetters) {X : Type v} [Finite X]
    (hX : Nat.card X ≤ b) {ρ : FreeGroup I →* Equiv.Perm X} (hρ : Admissible old ρ)
    {w : FreeGroup I} (hw : ρ w ≠ 1) :
    (universal old b detectLetters).eval w ≠ 1 := by
  obtain ⟨p, hp⟩ := exists_model_detecting old hX hρ hw
  intro he
  exact hp ((simultaneousKernel_iff old b w).mp
    (((universal old b detectLetters).eval_eq_one w).mp he) p)

/-- Every word relation from an earlier quotient survives in every other
earlier quotient when restricted to that relation's own alphabet. -/
theorem earlier_relation_of_coherence
    (coherent : ∀ T U : Proper S, T.val ⊆ U.val →
      (old T).toWordQuotient.Coherent (old U).toWordQuotient)
    {T U : Proper S} {w : FreeGroup I} (hw : w ∈ words (↑T.val : Set I))
    (he : (old T).toWordQuotient.eval w = 1) :
    (old U).toWordQuotient.eval w = 1 := by
  classical
  let V : Proper S := ⟨T.val ∩ U.val,
    lt_of_le_of_lt (Finset.inter_subset_left) T.property⟩
  let hVT := coherent V T Finset.inter_subset_left
  let hVU := coherent V U Finset.inter_subset_right
  let w' := cut (↑U.val : Set I) w
  have hword : w' ∈ words (↑V.val : Set I) := by
    simpa only [V, Finset.coe_inter] using cut_mem (E := (↑U.val : Set I)) hw
  have hV : (old V).toWordQuotient.eval w = 1 := by
    apply ((old V).toWordQuotient.eval_eq_one w).mpr
    exact hVT.kernel_le (((old T).toWordQuotient.eval_eq_one w).mp he)
  have hV' : (old V).toWordQuotient.eval w' = 1 := by
    -- Cut to V after cutting to U has the same value as cutting directly to V.
    have hc : (old V).toWordQuotient.eval.comp (cut (↑U.val : Set I)) =
        (old V).toWordQuotient.eval := by
      apply (FreeGroup.lift (α := I) (β := (old V).toWordQuotient.GroupOf)).symm.injective
      funext a
      simp only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply]
      by_cases ha : a ∈ U.val
      · rw [cut_of_mem ha]
      · rw [cut_of_notMem ha, map_one]
        exact ((old V).toWordQuotient.letter_eq_one
          (fun hv => ha (Finset.mem_inter.mp hv).2)).symm
    exact (DFunLike.congr_fun hc w).trans hV
  exact ((old U).toWordQuotient.eval_cut w).symm.trans (hVU.reflects w' hword hV')

/-- The left regular action witnesses every nontrivial value of the quotient. -/
def leftRegular (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := Equiv.ext fun x => one_mul x
  map_mul' x y := Equiv.ext fun z => mul_assoc x y z

theorem leftRegular_injective {G : Type*} [Group G] :
    Function.Injective (leftRegular G) := by
  intro x y he
  have hh : x * 1 = y * 1 := congrArg (fun p : Equiv.Perm G => p 1) he
  simpa only [mul_one] using hh

theorem old_regular_admissible
    (coherent : ∀ T U : Proper S, T.val ⊆ U.val →
      (old T).toWordQuotient.Coherent (old U).toWordQuotient)
    (T : Proper S) :
    Admissible old ((leftRegular _).comp (old T).toWordQuotient.eval) := by
  constructor
  · intro a ha
    change leftRegular _ ((old T).toWordQuotient.letter a) = 1
    rw [(old T).toWordQuotient.letter_eq_one (fun h => ha (le_of_lt T.property h)), map_one]
  · intro a
    change leftRegular _ ((old T).toWordQuotient.eval (FreeGroup.of a * FreeGroup.of a)) = 1
    rw [(old T).toWordQuotient.eval_eq_one _
      |>.mpr ((old T).toWordQuotient.involutions a), map_one]
  · intro U w hw he
    change leftRegular _ ((old T).toWordQuotient.eval w) = 1
    rw [earlier_relation_of_coherence old coherent hw he, map_one]

/-- The old quotient is unchanged on words in its own alphabet. -/
theorem coherent_universal [Finite I] {b : ℕ} (detectLetters)
    (coherent : ∀ T U : Proper S, T.val ⊆ U.val →
      (old T).toWordQuotient.Coherent (old U).toWordQuotient)
    (T : Proper S) (hT : Nat.card (old T).toWordQuotient.GroupOf ≤ b) :
    (old T).toWordQuotient.Coherent (universal old b detectLetters) := by
  constructor
  · intro w hw
    apply ((old T).toWordQuotient.eval_eq_one w).mp
    by_contra he
    have hd : ((leftRegular _).comp (old T).toWordQuotient.eval) w ≠ 1 := by
      intro hw'
      apply he
      apply leftRegular_injective
      exact hw'.trans (map_one (leftRegular _) |>.symm)
    exact universal_detects old detectLetters hT
      (old_regular_admissible old coherent T) hd
      (((universal old b detectLetters).eval_eq_one w).mpr hw)
  · intro w hw he
    apply ((universal old b detectLetters).eval_eq_one w).mpr
    exact (simultaneousKernel_iff old b w).mpr fun p => p.property.earlier T w hw he

/-- In the singleton case a transposition detects the only letter.
Otherwise its earlier singleton quotient acts by left multiplication. -/
theorem detects_each_letter {b : ℕ} (hb : 2 ≤ b)
    (coherent : ∀ T U : Proper S, T.val ⊆ U.val →
      (old T).toWordQuotient.Coherent (old U).toWordQuotient)
    (sizes : ∀ T : Proper S, Nat.card (old T).toWordQuotient.GroupOf ≤ b) :
    ∀ a ∈ S, ∃ ρ : Models old b, ρ.val (FreeGroup.of a) ≠ 1 := by
  classical
  intro a ha
  by_cases hall : S = {a}
  · let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let ρ := FreeGroup.lift fun x : I => if x = a then τ else 1
    apply exists_model_detecting old (b := b) (X := Fin 2) (by simpa using hb) (ρ := ρ)
    · constructor
      · intro x hx
        have hne : x ≠ a := fun he => hx (he.symm ▸ ha)
        simp [ρ, hne]
      · intro x
        by_cases hx : x = a
        · simp [ρ, hx, τ, Equiv.swap_mul_self]
        · simp [ρ, hx]
      · intro T w hw _
        have ht : T.val = ∅ := by
          apply Finset.card_eq_zero.mp
          have hlt := Finset.card_lt_card T.property
          have hcard : S.card = 1 := (congrArg Finset.card hall).trans (Finset.card_singleton _)
          omega
        have hw' : w = 1 := by
          change w ∈ alphabetSubgroup FreeGroup.of (↑T.val : Set I) at hw
          rw [ht, Finset.coe_empty, alphabetSubgroup_empty] at hw
          exact Subgroup.mem_bot.mp hw
        rw [hw', map_one]
    · simp [ρ, τ, Equiv.swap_eq_one_iff]
  · let T : Proper S := ⟨{a}, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr ha, Ne.symm hall⟩⟩
    apply exists_model_detecting old (sizes T) (old_regular_admissible old coherent T)
    intro he
    apply (old T).toWordQuotient.letter_ne_one (show a ∈ T.val from Finset.mem_singleton_self _)
    apply leftRegular_injective
    exact he.trans ((leftRegular _).map_one).symm

end RamseyGroups.AcyclicQuotients
