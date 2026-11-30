module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace RamseyGroups.PermutationEuler

open Equiv Equiv.Perm

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Number of cycles, with a fixed point counted as a one-element cycle. -/
def cycleCount (p : Equiv.Perm A) : Nat :=
  Fintype.card A - p.cycleType.sum + p.cycleType.card

/-- Apply the transpositions listed in a word, with the rightmost acting first. -/
def swapProduct (word : List (A × A)) : Equiv.Perm A :=
  (word.map fun t => Equiv.swap t.1 t.2).prod

omit [Fintype A] in
theorem swapProduct_append (u v : List (A × A)) :
    swapProduct (u ++ v) = swapProduct u * swapProduct v := by
  simp [swapProduct]

/-- Cycle decomposition gives a word of transpositions of length equal to
the number of letters minus the number of cycles. -/
theorem exists_swapProduct (p : Equiv.Perm A) :
    ∃ word : List (A × A), swapProduct word = p ∧
      word.length + cycleCount p = Fintype.card A := by
  suffices h : ∃ word : List (A × A), swapProduct word = p ∧
      word.length + p.cycleType.card = p.cycleType.sum by
    obtain ⟨word, hp, hn⟩ := h
    have hs := p.sum_cycleType_le
    exact ⟨word, hp, by unfold cycleCount; omega⟩
  induction p using Equiv.Perm.cycle_induction_on with
  | base_one => exact ⟨[], rfl, by simp⟩
  | base_cycles p hp =>
    have hp' := hp
    obtain ⟨x, hx, _⟩ := hp'
    let l := p.toList x
    have hl : l.formPerm = p := (Equiv.Perm.formPerm_toList p x).trans (hp.cycleOf_eq hx)
    have hlen : l.length = p.support.card := by
      simp only [l, Equiv.Perm.length_toList, hp.cycleOf_eq hx]
    have hword (l : List A) :
        swapProduct (List.zip l l.tail) = l.formPerm := by
      cases l with
      | nil => rfl
      | cons a t =>
        induction t generalizing a with
        | nil => rfl
        | cons b t ih =>
          change Equiv.swap a b * swapProduct (List.zip (b :: t) t) = _
          exact congrArg (Equiv.swap a b * ·) (ih b)
    refine ⟨List.zip l l.tail, (hword l).trans hl, ?_⟩
    rw [hp.cycleType]
    simp only [List.length_zip, List.length_tail, Multiset.card_singleton,
      Multiset.sum_singleton]
    have h₂ := hp.two_le_card_support
    omega
  | induction_disjoint p q hdis _ ihp ihq =>
    obtain ⟨u, hpu, hu⟩ := ihp
    obtain ⟨v, hqv, hv⟩ := ihq
    refine ⟨u ++ v, by rw [swapProduct_append, hpu, hqv], ?_⟩
    rw [hdis.cycleType_mul]
    simp only [List.length_append, Multiset.card_add, Multiset.sum_add]
    omega

/-- In an identity word, a transposition cannot simultaneously join distinct
invariant components of the prefix and distinct invariant components of
the suffix. -/
theorem identity_swap_separation (l r : Equiv.Perm A) {a b : A}
    (h : l * Equiv.swap a b * r = 1) (C D : Set A)
    (hC : Set.MapsTo l.symm C C) (hD : Set.MapsTo r D D)
    (haC : a ∈ C) (haD : a ∈ D) (hbC : b ∉ C) (hbD : b ∉ D) : False := by
  have hr : r = Equiv.swap a b * l⁻¹ := by
    rw [← mul_right_inj (a := l * Equiv.swap a b), h]
    simp [mul_assoc]
  have avoid {x : A} (hx : x ∈ C ∩ D) : r x ∈ C ∩ D ∧ r x ≠ a := by
    have hc : l.symm x ∈ C := hC hx.1
    have hd : r x ∈ D := hD hx.2
    have n₁ : l.symm x ≠ a := by
      intro he
      apply hbD
      rw [hr, Equiv.Perm.mul_apply] at hd
      change Equiv.swap a b (l.symm x) ∈ D at hd
      rwa [he, Equiv.swap_apply_left] at hd
    have n₂ : l.symm x ≠ b := fun he => hbC (he ▸ hc)
    have he : r x = l.symm x := by
      rw [hr, Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne n₁ n₂
    exact ⟨⟨he.symm ▸ hc, hd⟩, he ▸ n₁⟩
  let f : (C ∩ D : Set A) → (C ∩ D : Set A) := fun x => ⟨r x, (avoid x.2).1⟩
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (r.injective (congrArg Subtype.val hxy))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf ⟨a, haC, haD⟩
  exact (avoid x.2).2 (congrArg Subtype.val hx)

/-- Connectedness in the undirected graph of a word's transpositions. -/
def ConnectedBy (word : List (A × A)) (a b : A) : Prop :=
  Relation.EqvGen (fun x y => (x, y) ∈ word) a b

omit [Fintype A] [DecidableEq A] in
theorem connectedBy_of_subset {u v : List (A × A)} (h : u ⊆ v) {a b : A}
    (hab : ConnectedBy u a b) : ConnectedBy v a b :=
  Relation.EqvGen.mono (fun _ _ hp => h hp) _ _ hab

omit [Fintype A] in
theorem connectedBy_swapProduct (word : List (A × A)) (a : A) :
    ConnectedBy word a (swapProduct word a) := by
  induction word with
  | nil => exact Relation.EqvGen.refl _
  | cons e w ih =>
    have h₁ : ConnectedBy (e :: w) a (swapProduct w a) :=
      connectedBy_of_subset (fun _ he => List.mem_cons_of_mem _ he) ih
    change ConnectedBy (e :: w) a (Equiv.swap e.1 e.2 (swapProduct w a))
    refine Relation.EqvGen.trans _ _ _ h₁ ?_
    let b := swapProduct w a
    rcases e with ⟨x, y⟩
    by_cases h : b = x
    · rw [show swapProduct w a = x from h, Equiv.swap_apply_left]
      exact Relation.EqvGen.rel _ _ (List.mem_cons_self ..)
    · by_cases h' : b = y
      · rw [show swapProduct w a = y from h', Equiv.swap_apply_right]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (List.mem_cons_self ..))
      · rw [Equiv.swap_apply_of_ne_of_ne h h']
        exact Relation.EqvGen.refl _

/-- Each transposition in a word with product one connects vertices already
connected by the prefix or by the suffix. -/
theorem connectedBy_prefix_or_suffix {u v : List (A × A)} {a b : A}
    (h : swapProduct (u ++ (a, b) :: v) = 1) :
    ConnectedBy u a b ∨ ConnectedBy v a b := by
  classical
  by_contra hn
  have hu : ¬ ConnectedBy u a b := fun he => hn (Or.inl he)
  have hv : ¬ ConnectedBy v a b := fun he => hn (Or.inr he)
  let l := swapProduct u
  let r := swapProduct v
  have hword : l * Equiv.swap a b * r = 1 := by
    rw [swapProduct_append] at h
    change l * (Equiv.swap a b * r) = 1 at h
    simpa only [mul_assoc] using h
  let C := {x | ConnectedBy u a x}
  let D := {x | ConnectedBy v a x}
  apply identity_swap_separation l r hword C D
  · intro x hx
    have hh := connectedBy_swapProduct u (l.symm x)
    change ConnectedBy u (l.symm x) (l (l.symm x)) at hh
    rw [Equiv.apply_symm_apply] at hh
    exact Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.symm _ _ hh)
  · intro x hx
    exact Relation.EqvGen.trans _ _ _ hx (connectedBy_swapProduct v x)
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.refl _
  · exact hu
  · exact hv

/-- Connected components of the undirected graph of a word. -/
abbrev Components (word : List (A × A)) :=
  Quot (fun x y => (x, y) ∈ word)

def componentClass (word : List (A × A)) (x : A) : Components word :=
  Quot.mk _ x

omit [Fintype A] [DecidableEq A] in
theorem componentClass_eq_iff {word : List (A × A)} {x y : A} :
    componentClass word x = componentClass word y ↔ ConnectedBy word x y :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

noncomputable def componentCount (word : List (A × A)) : Nat := Nat.card (Components word)

omit [Fintype A] [DecidableEq A] in
private theorem componentClass_surjective (w : List (A × A)) :
    Function.Surjective (componentClass w) := fun x => Quot.inductionOn x (fun y => ⟨y, rfl⟩)

omit [Fintype A] [DecidableEq A] in
private def componentsMap {u v : List (A × A)} (h : u ⊆ v) :
    Components u → Components v :=
  Quot.lift (componentClass v) (fun _ _ hp => Quot.sound (h hp))

omit [Fintype A] [DecidableEq A] in
theorem componentCount_congr {u v : List (A × A)}
    (h : ∀ a b, ConnectedBy u a b ↔ ConnectedBy v a b) :
    componentCount u = componentCount v := by
  let f : Components u → Components v :=
    Quot.lift (componentClass v) (fun a b hp =>
      componentClass_eq_iff.2 ((h a b).1 (Relation.EqvGen.rel _ _ hp)))
  exact Nat.card_congr (Equiv.ofBijective f ⟨by
    rintro ⟨a⟩ ⟨b⟩ hab
    exact componentClass_eq_iff.2 ((h a b).2 (componentClass_eq_iff.1 hab)),
    fun x => Quot.inductionOn x (fun a => ⟨componentClass u a, rfl⟩)⟩)

omit [Fintype A] [DecidableEq A] in
theorem componentCount_eq_if_joined {w : List (A × A)} {a b : A}
    (h : ConnectedBy w a b) : componentCount ((a, b) :: w) = componentCount w := by
  apply componentCount_congr
  intro x y
  refine ⟨?_, connectedBy_of_subset (fun _ hh => List.mem_cons_of_mem _ hh)⟩
  intro hh
  induction hh with
  | rel x y hp =>
    rcases List.mem_cons.mp hp with he | hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact h
    · exact Relation.EqvGen.rel _ _ hp
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ hx hy => exact Relation.EqvGen.trans _ _ _ hx hy

omit [DecidableEq A] in
/-- Adding a transposition can merge at most two connected components. -/
theorem componentCount_le_add_one (word : List (A × A)) (a b : A) :
    componentCount word ≤ componentCount ((a, b) :: word) + 1 := by
  classical
  let qa := componentClass word a
  let qb := componentClass word b
  let m := componentsMap (u := word) (v := (a, b) :: word)
    (fun _ hh => List.mem_cons_of_mem _ hh)
  let collapse (q : Components word) := if q = qa then qb else q
  have hr (x y : A) (he : (x, y) ∈ (a, b) :: word) :
      collapse (componentClass word x) = collapse (componentClass word y) := by
    rcases List.mem_cons.mp he with he | hw
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [collapse, qa, qb]
    · exact congrArg collapse (Quot.sound hw)
  let recover : Components ((a, b) :: word) → Components word :=
    Quot.lift (collapse ∘ componentClass word) hr
  have hrecover (x : Components word) : recover (m x) = collapse x :=
    Quot.inductionOn x (fun _ => rfl)
  let f (q : Components word) : Option (Components ((a, b) :: word)) :=
    if q = qa then none else some (m q)
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = qa <;> by_cases hy : y = qa
    · exact hx.trans hy.symm
    · simp [f, hx, hy] at hxy
    · simp [f, hx, hy] at hxy
    · simp only [f, hx, hy, ite_false, Option.some.injEq] at hxy
      have he := congrArg recover hxy
      simpa [hrecover, collapse, hx, hy] using he
  have : Fintype (Components ((a, b) :: word)) := Fintype.ofFinite _
  have card : Nat.card (Option (Components ((a, b) :: word))) =
      Nat.card (Components ((a, b) :: word)) + 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  exact (Nat.card_le_card_of_injective f hf).trans_eq card

omit [Fintype A] [DecidableEq A] in
private theorem componentCount_append_eq_cons (u : List (A × A)) (t : A × A) :
    componentCount (u ++ [t]) = componentCount (t :: u) := by
  apply componentCount_congr
  intro a b
  exact ⟨connectedBy_of_subset (fun p hp => by simpa [or_comm] using hp),
    connectedBy_of_subset (fun p hp => by simpa [or_comm] using hp)⟩

/-- In a word whose product is one, count the component reductions of
inserting an interval from both directions. Each letter contributes at most
one to the sum because the left and right merges are disjoint. -/
theorem identity_word_component_bound (u m v : List (A × A))
    (h : swapProduct (u ++ m ++ v) = 1) :
    componentCount u + componentCount v ≤
      m.length + componentCount (u ++ m) + componentCount (m ++ v) := by
  induction m generalizing u with
  | nil => simp
  | cons t m ih =>
    obtain ⟨a, b⟩ := t
    have h' : swapProduct ((u ++ [(a, b)]) ++ m ++ v) = 1 := by
      simpa only [List.append_assoc, List.singleton_append] using h
    have hi := ih (u ++ [(a, b)]) h'
    simp only [List.append_assoc, List.singleton_append] at hi
    have hs : ConnectedBy u a b ∨ ConnectedBy (m ++ v) a b :=
      connectedBy_prefix_or_suffix (by simpa only [List.append_assoc, List.cons_append] using h)
    have he := componentCount_append_eq_cons u (a, b)
    have hlu := componentCount_le_add_one u a b
    have hrv := componentCount_le_add_one (m ++ v) a b
    rw [← he] at hlu
    simp only [List.cons_append, List.length_cons]
    rcases hs with hl | hr
    · have hq := (componentCount_eq_if_joined hl).symm
      rw [← he] at hq
      omega
    · have hq := (componentCount_eq_if_joined hr).symm
      omega

omit [DecidableEq A] in
@[simp] theorem componentCount_nil : componentCount ([] : List (A × A)) = Fintype.card A := by
  rw [← Nat.card_eq_fintype_card, componentCount]
  symm
  apply Nat.card_congr (Equiv.ofBijective (componentClass []) ⟨?_, componentClass_surjective []⟩)
  intro a b hab
  have hr := componentClass_eq_iff.mp hab
  clear hab
  induction hr with
  | rel a b h => simp at h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

omit [Fintype A] [DecidableEq A] in
theorem componentCount_le_one_of_connected (word : List (A × A))
    (h : ∀ a b, ConnectedBy word a b) : componentCount word ≤ 1 := by
  have : Subsingleton (Components word) := ⟨fun x y => Quot.inductionOn x fun a =>
    Quot.inductionOn y fun b => componentClass_eq_iff.2 (h a b)⟩
  simpa [componentCount] using
    (Nat.card_le_card_of_injective (fun _ : Components word => ()) (fun _ _ _ => Subsingleton.elim _ _))

/-- A connected transposition word of product one uses at least twice as
many transpositions as are needed to connect its letters. -/
theorem connected_identity_length (word : List (A × A))
    (hp : swapProduct word = 1) (hc : ∀ a b, ConnectedBy word a b) :
    2 * Fintype.card A ≤ word.length + 2 := by
  have hb := identity_word_component_bound [] word [] (by simpa using hp)
  simp only [List.nil_append, List.append_nil, componentCount_nil] at hb
  have he := componentCount_le_one_of_connected word hc
  omega

/-- Euler's cycle inequality for a transitive pair of permutations. -/
theorem cycleCount_euler (p q : Equiv.Perm A)
    (connected : ∀ a b, Relation.EqvGen (fun x y => p x = y ∨ q x = y) a b) :
    cycleCount p + cycleCount q + cycleCount (p * q) ≤ Fintype.card A + 2 := by
  obtain ⟨u, up, hu⟩ := exists_swapProduct p
  obtain ⟨v, vq, hv⟩ := exists_swapProduct q
  obtain ⟨w, wr, hw⟩ := exists_swapProduct ((p * q)⁻¹)
  let word := (u ++ v) ++ w
  have hp : swapProduct word = 1 := by
    simp [word, swapProduct_append, up, vq, wr]
  have iu : u ⊆ word := by
    intro a ha
    exact List.mem_append_left _ (List.mem_append_left _ ha)
  have iv : v ⊆ word := by
    intro a ha
    exact List.mem_append_left _ (List.mem_append_right _ ha)
  have hc (a b : A) : ConnectedBy word a b := by
    have hh := connected a b
    induction hh with
    | rel x y hp =>
      rcases hp with he | he
      · exact he ▸ up ▸ connectedBy_of_subset iu (connectedBy_swapProduct u x)
      · exact he ▸ vq ▸ connectedBy_of_subset iv (connectedBy_swapProduct v x)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ hx hy => exact Relation.EqvGen.trans _ _ _ hx hy
  have hbound := connected_identity_length word hp hc
  simp only [word, List.length_append] at hbound
  have hinv : cycleCount ((p * q)⁻¹) = cycleCount (p * q) := by
    simp only [cycleCount, Equiv.Perm.cycleType_inv]
  rw [hinv] at hw
  omega

private noncomputable def cycleTag (p : Equiv.Perm A) (a : A) :
    Function.fixedPoints p ⊕ p.cycleFactorsFinset :=
  if h : p a = a then .inl ⟨a, h⟩ else
    .inr ⟨p.cycleOf a, cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 h)⟩

private theorem cycleTag_eq_iff (p : Equiv.Perm A) (a b : A) :
    cycleTag p a = cycleTag p b ↔ p.SameCycle a b := by
  by_cases ha : p a = a <;> by_cases hb : p b = b
  · simp only [cycleTag, dite_eq_left ha, dite_eq_left hb, Sum.inl.injEq]
    exact ⟨fun h => (congrArg Subtype.val h).sameCycle p, fun h => Subtype.ext (h.eq_of_left ha)⟩
  · simp only [cycleTag, dite_eq_left ha, dite_eq_right hb, reduceCtorEq, false_iff]
    exact fun h => hb (h.apply_eq_self_iff.1 ha)
  · simp only [cycleTag, dite_eq_right ha, dite_eq_left hb, reduceCtorEq, false_iff]
    exact fun h => ha (h.apply_eq_self_iff.2 hb)
  · simp only [cycleTag, dite_eq_right ha, dite_eq_right hb, Sum.inr.injEq, Subtype.mk.injEq]
    exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.2 ha) (mem_support.2 hb)).symm

private theorem cycleTag_surjective (p : Equiv.Perm A) :
    Function.Surjective (cycleTag p) := by
  rintro (a | c)
  · exact ⟨a.1, by simp [cycleTag, show p a.1 = a.1 from a.2]⟩
  · have hc := (mem_cycleFactorsFinset_iff.mp c.2).1
    obtain ⟨a, ha⟩ := hc.nonempty_support
    have hpa : p a ≠ a := mem_support.mp (mem_cycleFactorsFinset_support_le c.2 ha)
    have he := (p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c.1 c.2 a).2 ha
    refine ⟨a, ?_⟩
    simp only [cycleTag, dite_eq_right hpa, Sum.inr.injEq]
    exact Subtype.ext he.symm

/-- The cycle count equals the cardinality of the set of all permutation
orbits, including one-element cycles. -/
theorem cycleCount_eq_card_orbits (p : Equiv.Perm A) :
    cycleCount p = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) := by
  let f : Quotient (Equiv.Perm.SameCycle.setoid p) → Function.fixedPoints p ⊕ p.cycleFactorsFinset :=
    Quotient.lift (cycleTag p) (fun a b h => (cycleTag_eq_iff p a b).2 h)
  have hf : Function.Bijective f := ⟨by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y h => ?_)
    exact Quotient.sound ((cycleTag_eq_iff p x y).1 h), fun x => by
      obtain ⟨a, ha⟩ := cycleTag_surjective p x
      exact ⟨Quotient.mk _ a, ha⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_sum,
    Equiv.Perm.card_fixedPoints, Fintype.card_coe]
  simp [cycleCount, Equiv.Perm.cycleType_def]

/-- Invariant parts of a partition contain entire cycles, so the cycle
count is the sum of the cycle counts obtained by restriction. -/
theorem cycleCount_restrict_partition (p : Equiv.Perm A) (s t : Set A)
    [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    (hs : ∀ a, p a ∈ s ↔ a ∈ s) (ht : ∀ a, p a ∈ t ↔ a ∈ t)
    (disj : ∀ a, a ∈ s → a ∉ t) (cover : ∀ a, a ∈ s ∨ a ∈ t) :
    cycleCount p = cycleCount (p.subtypePerm hs) + cycleCount (p.subtypePerm ht) := by
  let q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let qs := Quotient (Equiv.Perm.SameCycle.setoid (p.subtypePerm hs))
  let qt := Quotient (Equiv.Perm.SameCycle.setoid (p.subtypePerm ht))
  let left : qs → q := Quotient.lift (fun a : s => Quotient.mk _ a.val)
    (fun _ _ h => Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.1 h))
  let right : qt → q := Quotient.lift (fun a : t => Quotient.mk _ a.val)
    (fun _ _ h => Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.1 h))
  let f : qs ⊕ qt → q := Sum.elim left right
  have hclosed {a b : A} (hab : p.SameCycle a b) (ha : a ∈ s) : b ∈ s := by
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hs _).2 ih
  have hf : Function.Bijective f := ⟨by
    rintro (a | a) (b | b) he
    · apply congrArg Sum.inl
      revert he
      refine Quotient.inductionOn₂ a b (fun x y h => ?_)
      exact Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 (Quotient.exact h))
    · exfalso
      revert he
      refine Quotient.inductionOn₂ a b (fun x y h => ?_)
      exact disj y.val (hclosed (Quotient.exact h) x.property) y.property
    · exfalso
      revert he
      refine Quotient.inductionOn₂ a b (fun x y h => ?_)
      exact disj x.val (hclosed (Quotient.exact h.symm) y.property) x.property
    · apply congrArg Sum.inr
      revert he
      refine Quotient.inductionOn₂ a b (fun x y h => ?_)
      exact Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 (Quotient.exact h)),
    fun x => Quotient.inductionOn x (fun a => by
      rcases cover a with ha | ha
      · exact ⟨Sum.inl (Quotient.mk _ (⟨a, ha⟩ : s)), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ (⟨a, ha⟩ : t)), rfl⟩)⟩
  rw [cycleCount_eq_card_orbits, cycleCount_eq_card_orbits (p.subtypePerm hs),
    cycleCount_eq_card_orbits (p.subtypePerm ht)]
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans Nat.card_sum

end RamseyGroups.PermutationEuler
