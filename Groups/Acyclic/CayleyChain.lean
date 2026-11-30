module

public import Groups.Acyclic.ChainQuotient
public import Groups.Acyclic.Retractions
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Quot

public section

/-!
# Opening a chain of cosets

Consecutive coset blocks are glued along their actual intersection. If
consecutive triples have no common point, these seams are disjoint. The
right Cayley action of the letters glues to a permutation model on the chain.
-/

namespace RamseyGroups.CayleyChain

open scoped Pointwise

universe u v

section

variable {I : Type u} {G : Type v} [Group G] {n : ℕ}
variable (s : I → G) (D : Fin n → Set I) (anchor : Fin n → G)

/-- All points of one block, with the block as a tag. -/
abbrev Raw := Σ i : Fin n, ↥(anchor i • (alphabetSubgroup s (D i) : Set G))

theorem raw_ext {x y : Raw s D anchor} (hb : x.1 = y.1) (hp : x.2.1 = y.2.1) :
    x = y := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  dsimp at hb hp
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext hp)

variable (hdisjoint : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
  ¬ ∃ x : G, x ∈ anchor i • (alphabetSubgroup s (D i) : Set G) ∧
    x ∈ anchor j • (alphabetSubgroup s (D j) : Set G) ∧
    x ∈ anchor k • (alphabetSubgroup s (D k) : Set G))

/-- The open chain identifies equal representatives in consecutive blocks. -/
@[expose] def seams : ChainSeams (Raw s D anchor) (fun x => x.1.val) where
  seam x y := y.1.val = x.1.val + 1 ∧ x.2.1 = y.2.1
  successor := fun _ _ h => h.1
  right_unique := fun _ _ _ h₁ h₂ =>
    raw_ext _ _ _ (Fin.ext (h₁.1.trans h₂.1.symm)) (h₁.2.symm.trans h₂.2)
  left_unique := fun _ _ _ h₁ h₂ =>
    raw_ext _ _ _ (Fin.ext (Nat.succ.inj (h₁.1.symm.trans h₂.1))) (h₁.2.trans h₂.2.symm)
  disjoint := fun x y z h₁ h₂ => hdisjoint x.1 y.1 z.1 h₁.1 h₂.1
    ⟨y.2.1, h₁.2 ▸ x.2.2, y.2.2, h₂.2.symm ▸ z.2.2⟩

private theorem coset_mul {i : Fin n} {x g : G}
    (hx : x ∈ anchor i • (alphabetSubgroup s (D i) : Set G))
    (hg : g ∈ alphabetSubgroup s (D i)) :
    x * g ∈ anchor i • (alphabetSubgroup s (D i) : Set G) := by
  apply (mem_leftCoset_iff _).2
  rw [← mul_assoc]
  exact (alphabetSubgroup s (D i)).mul_mem ((mem_leftCoset_iff _).1 hx) hg

private noncomputable def actRaw (a : I) (x : Raw s D anchor) : Raw s D anchor := by
  classical
  exact if h : a ∈ D x.1 then
    ⟨x.1, x.2.1 * s a, coset_mul s D anchor x.2.2 (Subgroup.subset_closure ⟨a, h, rfl⟩)⟩
  else x

private theorem actRaw_apply_of_mem {a : I} (x : Raw s D anchor) (h : a ∈ D x.1) :
    actRaw s D anchor a x =
      ⟨x.1, x.2.1 * s a, coset_mul s D anchor x.2.2 (Subgroup.subset_closure ⟨a, h, rfl⟩)⟩ := by
  classical
  simp [actRaw, h]

private theorem actRaw_apply_of_not_mem {a : I} (x : Raw s D anchor) (h : a ∉ D x.1) :
    actRaw s D anchor a x = x := by
  classical
  simp [actRaw, h]

private theorem actRaw_tag (a : I) (x : Raw s D anchor) :
    (actRaw s D anchor a x).1 = x.1 := by
  by_cases h : a ∈ D x.1
  · rw [actRaw_apply_of_mem s D anchor x h]
  · rw [actRaw_apply_of_not_mem s D anchor x h]

variable (hinv : ∀ a, s a * s a = 1)

include hinv in
private theorem actRaw_inv (a : I) : Function.Involutive (actRaw s D anchor a) := by
  intro x
  by_cases h : a ∈ D x.1
  · have h' : a ∈ D (actRaw s D anchor a x).1 := by rwa [actRaw_tag]
    rw [actRaw_apply_of_mem s D anchor _ h']
    apply raw_ext s D anchor
    · exact actRaw_tag s D anchor a x
    · change (actRaw s D anchor a x).2.1 * s a = x.2.1
      rw [actRaw_apply_of_mem s D anchor x h]
      change (x.2.1 * s a) * s a = x.2.1
      rw [mul_assoc, hinv, mul_one]
  · rw [actRaw_apply_of_not_mem s D anchor x h, actRaw_apply_of_not_mem s D anchor x h]

/-- Every letter acts on the chain as an involution, retaining its original
action on all blocks supporting that letter. -/
noncomputable def letterInvolution (a : I) : (seams s D anchor hdisjoint).OpenInvolution where
  perm := {
    toFun := actRaw s D anchor a
    invFun := actRaw s D anchor a
    left_inv := actRaw_inv s D anchor hinv a
    right_inv := actRaw_inv s D anchor hinv a
  }
  supported := {x | a ∈ D x.1}
  involutive := actRaw_inv s D anchor hinv a
  support_inv := fun x hx => by
    change a ∈ D (actRaw s D anchor a x).1
    rwa [actRaw_tag]
  compatible := by
    intro x y hxy hx hy
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · change (actRaw s D anchor a y).1.val = (actRaw s D anchor a x).1.val + 1
      simpa only [actRaw_tag] using hxy.1
    · change (actRaw s D anchor a x).2.1 = (actRaw s D anchor a y).2.1
      rw [actRaw_apply_of_mem s D anchor x hx, actRaw_apply_of_mem s D anchor y hy]
      exact congrArg (fun z => z * s a) hxy.2

/-- The raw letter action preserves the block index. -/
theorem letterInvolution_tag (a : I) (x : Raw s D anchor) :
    ((letterInvolution s D anchor hdisjoint hinv a).perm x).1 = x.1 :=
  actRaw_tag s D anchor a x

/-- On a supported block the underlying label is multiplied by the letter. -/
theorem letterInvolution_value (a : I) (x : Raw s D anchor) (h : a ∈ D x.1) :
    ((letterInvolution s D anchor hdisjoint hinv a).perm x).2.1 = x.2.1 * s a := by
  change (actRaw s D anchor a x).2.1 = _
  rw [actRaw_apply_of_mem s D anchor x h]

@[simp]
theorem mem_letterInvolution_supported (a : I) (x : Raw s D anchor) :
    x ∈ (letterInvolution s D anchor hdisjoint hinv a).supported ↔ a ∈ D x.1 :=
  Iff.rfl


abbrev Vertices := (seams s D anchor hdisjoint).Vertices

/-- The state count of a chain is at most the sum of the sizes of its blocks,
bounded above here by the number of blocks times the ambient group size. -/
theorem card_vertices_le [Finite G] :
    Nat.card (Vertices s D anchor hdisjoint) ≤ n * Nat.card G := by
  have hquot : Function.Surjective (seams s D anchor hdisjoint).quotientMap :=
    Quotient.mk_surjective
  let f (x : Raw s D anchor) : Fin n × G := (x.1, x.2.1)
  have hinj : Function.Injective f := by
    intro x y heq
    exact raw_ext s D anchor (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  calc
    Nat.card (Vertices s D anchor hdisjoint) ≤ Nat.card (Raw s D anchor) :=
      Nat.card_le_card_of_surjective _ hquot
    _ ≤ Nat.card (Fin n × G) := Nat.card_le_card_of_injective f hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fin]

/-- Bound the number of chain vertices by the largest block size. The
ambient group may be much bigger than its proper alphabet subgroups. -/
theorem card_vertices_le_of_blocks [Finite G] {b : ℕ}
    (hb : ∀ i, Nat.card (alphabetSubgroup s (D i)) ≤ b) :
    Nat.card (Vertices s D anchor hdisjoint) ≤ n * b := by
  have hquot : Function.Surjective (seams s D anchor hdisjoint).quotientMap :=
    Quotient.mk_surjective
  calc
    Nat.card (Vertices s D anchor hdisjoint) ≤ Nat.card (Raw s D anchor) :=
      Nat.card_le_card_of_surjective _ hquot
    _ = ∑ i : Fin n, Nat.card (alphabetSubgroup s (D i)) :=
      Nat.card_congr (Equiv.sigmaCongrRight fun i =>
        (alphabetSubgroup s (D i)).leftCosetEquivSubgroup (anchor i)) |>.trans Nat.card_sigma
    _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => hb i
    _ = n * b := by simp

/-- The canonical evaluation of words in the glued permutations. -/
@[expose] noncomputable def representation : FreeGroup I →* Equiv.Perm (Vertices s D anchor hdisjoint) :=
  FreeGroup.lift fun a => (letterInvolution s D anchor hdisjoint hinv a).glue

/-- Embed a point of a block in the chain. -/
@[expose] def point (i : Fin n) (x : ↥(anchor i • (alphabetSubgroup s (D i) : Set G))) :
    Vertices s D anchor hdisjoint :=
  (seams s D anchor hdisjoint).quotientMap ⟨i, x⟩

/-- Adjacent block occurrences of a shared point agree on the chain. -/
theorem point_eq_of_adjacent {i j : Fin n} (h : j.val = i.val + 1)
    {x : ↥(anchor i • (alphabetSubgroup s (D i) : Set G))}
    {y : ↥(anchor j • (alphabetSubgroup s (D j) : Set G))} (hxy : x.1 = y.1) :
    point s D anchor hdisjoint i x = point s D anchor hdisjoint j y :=
  (seams s D anchor hdisjoint).quotientMap_eq_iff.mpr (Or.inr (Or.inl ⟨h, hxy⟩))

private theorem eval_mem_alphabet {E : Set I} {w : FreeGroup I}
    (h : w ∈ alphabetSubgroup FreeGroup.of E) : FreeGroup.lift s w ∈ alphabetSubgroup s E := by
  have hh := Subgroup.mem_map_of_mem (FreeGroup.lift s) h
  change _ ∈ (Subgroup.closure (FreeGroup.of '' E)).map _ at hh
  simpa only [MonoidHom.map_closure, Set.image_image, FreeGroup.lift_apply_of, alphabetSubgroup, Function.comp_apply] using hh

/-- A word from a block alphabet moves points of that block by the
original right Cayley action. Permutation multiplication composes on the
left, so the action is by the inverse of the evaluated group element. -/
theorem representation_apply_in_block (i : Fin n) {w : FreeGroup I}
    (hw : w ∈ alphabetSubgroup FreeGroup.of (D i)) :
    ∀ x : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)),
      ∃ y : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)),
        y.1 = x.1 * (FreeGroup.lift s w)⁻¹ ∧
        representation s D anchor hdisjoint hinv w (point s D anchor hdisjoint i x) =
          point s D anchor hdisjoint i y := by
  let ρ := representation s D anchor hdisjoint hinv
  let f := point s D anchor hdisjoint i
  let ev := FreeGroup.lift s
  change ∀ x : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)),
    ∃ y : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)), y.1 = x.1 * (ev w)⁻¹ ∧ ρ w (f x) = f y
  refine Subgroup.closure_induction (p := fun w _ =>
    ∀ x : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)),
      ∃ y : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)),
        y.1 = x.1 * (ev w)⁻¹ ∧ ρ w (f x) = f y) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, ha, rfl⟩ x
    let y : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)) :=
      ⟨x.1 * s a, coset_mul s D anchor x.2 (Subgroup.subset_closure ⟨a, ha, rfl⟩)⟩
    refine ⟨y, ?_, ?_⟩
    · have hself : (s a)⁻¹ = s a := inv_eq_of_mul_eq_one_right (hinv a)
      simp [y, ev, hself]
    · change ρ (FreeGroup.of a) ((seams s D anchor hdisjoint).quotientMap ⟨i, x⟩) =
        (seams s D anchor hdisjoint).quotientMap ⟨i, y⟩
      simp only [ρ, representation, FreeGroup.lift_apply_of]
      let p := letterInvolution s D anchor hdisjoint hinv a
      change p.glue ((seams s D anchor hdisjoint).quotientMap ⟨i, x⟩) = _
      rw [p.glue_apply_of_supported (show (⟨i, x⟩ : Raw s D anchor) ∈ p.supported from ha)]
      congr 1
      exact actRaw_apply_of_mem s D anchor ⟨i, x⟩ ha
  · intro x
    exact ⟨x, by simp, by simp⟩
  · intro a b _ _ ha hb x
    obtain ⟨y, hy, hea⟩ := hb x
    obtain ⟨z, hz, heb⟩ := ha y
    refine ⟨z, ?_, ?_⟩
    · rw [hz, hy, map_mul, mul_inv_rev, mul_assoc]
    · rw [map_mul, Equiv.Perm.mul_apply, hea, heb]
  · intro w hw ih x
    let y : ↥(anchor i • (alphabetSubgroup s (D i) : Set G)) :=
      ⟨x.1 * ev w, coset_mul s D anchor x.2 (by exact eval_mem_alphabet s hw)⟩
    obtain ⟨z, hz, hz'⟩ := ih y
    have hzval : z = x := Subtype.ext (by simp [hz, y, mul_assoc])
    refine ⟨y, by simp [y], ?_⟩
    apply (ρ w).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
      hz', hzval]

private theorem wordProduct_moves_across_chain {X : Type*}
    (ρ : FreeGroup I →* Equiv.Perm X) (m : ℕ)
    (w : Fin (m + 1) → FreeGroup I) (entry exit : Fin (m + 1) → X)
    (hstep : ∀ i, ρ (w i) (exit i) = entry i)
    (hnext : ∀ i : Fin m, entry i.succ = exit i.castSucc) :
    ρ (List.ofFn w).prod (exit (Fin.last m)) = entry 0 := by
  induction m with
  | zero =>
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    simpa [hlast] using hstep 0
  | succ m ih =>
    have htail :=
      ih (fun i => w i.succ) (fun i => entry i.succ) (fun i => exit i.succ)
        (fun i => hstep i.succ) (fun i => hnext i.succ)
    simp only [Fin.succ_last] at htail
    rw [List.ofFn_succ, List.prod_cons, map_mul, Equiv.Perm.mul_apply, htail, hnext 0]
    exact hstep 0

/-- An open chain of at least three blocks detects every word product that
walks from the first entry to the last exit along the specified seams. -/
theorem detects_wordProduct (m : ℕ)
    (s : I → G) (D : Fin (m + 3) → Set I) (anchor : Fin (m + 3) → G)
    (hdisjoint : ∀ i j k : Fin (m + 3), j.val = i.val + 1 → k.val = j.val + 1 →
      ¬ ∃ x : G, x ∈ anchor i • (alphabetSubgroup s (D i) : Set G) ∧
        x ∈ anchor j • (alphabetSubgroup s (D j) : Set G) ∧
        x ∈ anchor k • (alphabetSubgroup s (D k) : Set G))
    (hinv : ∀ a, s a * s a = 1)
    (w : Fin (m + 3) → FreeGroup I)
    (entry exit : ∀ i, ↥(anchor i • (alphabetSubgroup s (D i) : Set G)))
    (hw : ∀ i, w i ∈ alphabetSubgroup FreeGroup.of (D i))
    (hword : ∀ i, FreeGroup.lift s (w i) = (entry i).1⁻¹ * (exit i).1)
    (hnext : ∀ i : Fin (m + 2), (entry i.succ).1 = (exit i.castSucc).1) :
    representation s D anchor hdisjoint hinv (List.ofFn w).prod ≠ 1 := by
  let ρ := representation s D anchor hdisjoint hinv
  let f (i : Fin (m + 3)) := point s D anchor hdisjoint i (entry i)
  let g (i : Fin (m + 3)) := point s D anchor hdisjoint i (exit i)
  have hstep (i : Fin (m + 3)) : ρ (w i) (g i) = f i := by
    obtain ⟨y, hy, hρ⟩ := representation_apply_in_block s D anchor hdisjoint hinv
      i (hw i) (exit i)
    have hyeq : y = entry i := Subtype.ext (by rw [hy, hword]; simp)
    simpa only [hyeq] using hρ
  have hjoin (i : Fin (m + 2)) : f i.succ = g i.castSucc :=
    (point_eq_of_adjacent s D anchor hdisjoint (by rfl) (hnext i).symm).symm
  have hmoves := wordProduct_moves_across_chain ρ (m + 2) w f g hstep hjoin
  intro heq
  change ρ (List.ofFn w).prod = 1 at heq
  rw [heq, Equiv.Perm.one_apply] at hmoves
  apply (seams s D anchor hdisjoint).quotientMap_ne_of_separated
    (x := ⟨0, entry 0⟩) (y := ⟨Fin.last (m + 2), exit (Fin.last (m + 2))⟩)
  · change 0 + 1 < m + 2
    omega
  · exact hmoves.symm

private theorem alphabet_map_of_eval (s : I → G) (E : Set I) :
    (alphabetSubgroup FreeGroup.of E).map (FreeGroup.lift s) = alphabetSubgroup s E := by
  simp only [alphabetSubgroup, MonoidHom.map_closure, Set.image_image,
    FreeGroup.lift_apply_of]

private theorem fin_add_one_eq_of_succ_eq {N : ℕ} [NeZero N] {i j : Fin N}
    (h : j.val = i.val + 1) : i + 1 = j := by
  apply Fin.ext
  change (i.val + 1 % N) % N = j.val
  rw [Nat.add_mod_mod, ← h, Nat.mod_eq_of_lt j.isLt]

/-- Every cyclic sequence of at least three cosets lacking a common point
on each consecutive triple gives a finite involution action separating
the word along its seams. -/
theorem detects_forbidden_coset_cycle [Finite G] (m : ℕ)
    (s : I → G) (D : Fin (m + 3) → Set I) (anchor : Fin (m + 3) → G)
    (hinv : ∀ a, s a * s a = 1)
    (boundary : Fin (m + 3) → G)
    (hb : ∀ i, boundary i ∈ anchor i • (alphabetSubgroup s (D i) : Set G))
    (hb' : ∀ i, boundary (i + 1) ∈ anchor i • (alphabetSubgroup s (D i) : Set G))
    (hbad : ∀ i, ¬∃ x : G, x ∈ anchor i • (alphabetSubgroup s (D i) : Set G) ∧
      x ∈ anchor (i + 1) • (alphabetSubgroup s (D (i + 1)) : Set G) ∧
      x ∈ anchor (i + 1 + 1) • (alphabetSubgroup s (D (i + 1 + 1)) : Set G)) :
    ∃ (X : Type v) (_ : Finite X) (ρ : FreeGroup I →* Equiv.Perm X)
      (w : Fin (m + 3) → FreeGroup I),
      Nat.card X ≤ (m + 3) * Nat.card G ∧ (∀ a, ρ (FreeGroup.of a) * ρ (FreeGroup.of a) = 1) ∧
      (∀ i, w i ∈ alphabetSubgroup FreeGroup.of (D i)) ∧
      (∀ i, FreeGroup.lift s (w i) = (boundary i)⁻¹ * boundary (i + 1)) ∧
      ρ (List.ofFn w).prod ≠ 1 := by
  have hdisjoint (i j k : Fin (m + 3)) (hij : j.val = i.val + 1) (hjk : k.val = j.val + 1) :
      ¬∃ x : G, x ∈ anchor i • (alphabetSubgroup s (D i) : Set G) ∧
        x ∈ anchor j • (alphabetSubgroup s (D j) : Set G) ∧
        x ∈ anchor k • (alphabetSubgroup s (D k) : Set G) := by
    rw [← fin_add_one_eq_of_succ_eq hjk, ← fin_add_one_eq_of_succ_eq hij]
    exact hbad i
  have hwords (i : Fin (m + 3)) : ∃ w ∈ alphabetSubgroup FreeGroup.of (D i),
      FreeGroup.lift s w = (boundary i)⁻¹ * boundary (i + 1) := by
    apply Subgroup.mem_map.mp
    rw [alphabet_map_of_eval]
    exact (leftCoset_eq_iff (alphabetSubgroup s (D i))).1
      (((leftCoset_eq_iff _).2 ((mem_leftCoset_iff _).1 (hb i))).symm.trans <|
        (leftCoset_eq_iff _).2 ((mem_leftCoset_iff _).1 (hb' i)))
  choose w hw hword using hwords
  refine ⟨Vertices s D anchor hdisjoint, inferInstance, representation s D anchor hdisjoint hinv,
    w, card_vertices_le s D anchor hdisjoint, ?_, hw, hword, ?_⟩
  · intro a
    ext x
    simp only [representation, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact ChainSeams.OpenInvolution.glue_involution _ x
  · refine detects_wordProduct m s D anchor hdisjoint hinv w
      (fun i => ⟨boundary i, hb i⟩) (fun i => ⟨boundary (i + 1), hb' i⟩) hw hword ?_
    intro i
    exact congrArg boundary (fin_add_one_eq_of_succ_eq (i := i.castSucc) (j := i.succ) rfl).symm

end

end RamseyGroups.CayleyChain
