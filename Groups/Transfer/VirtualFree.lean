module

public import Groups.Transfer.FiniteStar
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

/-! Free-group labels for the finite quotient of a star of groups. -/

namespace RamseyGroups.Transfer.StarAmalgam

open Monoid

universe u v w

section Cursor

variable {Q : Type u} {F : Type v}

/-- A right translation of the finite quotient, with a group-valued label
at each initial position. -/
@[ext]
structure LabeledTranslation (Q : Type u) (F : Type v) where
  shift : Q
  label : Q → F

namespace LabeledTranslation

variable [Group Q] [Group F]

instance : Mul (LabeledTranslation Q F) :=
  ⟨fun a b => ⟨a.shift * b.shift, fun p => a.label p * b.label (p * a.shift)⟩⟩

instance : One (LabeledTranslation Q F) := ⟨⟨1, fun _ => 1⟩⟩

instance : Inv (LabeledTranslation Q F) :=
  ⟨fun a => ⟨a.shift⁻¹, fun p => (a.label (p * a.shift⁻¹))⁻¹⟩⟩

@[simp] theorem mul_shift (a b : LabeledTranslation Q F) :
    (a * b).shift = a.shift * b.shift := rfl

@[simp] theorem mul_label (a b : LabeledTranslation Q F) (p : Q) :
    (a * b).label p = a.label p * b.label (p * a.shift) := rfl

@[simp] theorem one_shift : (1 : LabeledTranslation Q F).shift = 1 := rfl

@[simp] theorem one_label (p : Q) : (1 : LabeledTranslation Q F).label p = 1 := rfl

@[simp] theorem inv_shift (a : LabeledTranslation Q F) : a⁻¹.shift = a.shift⁻¹ := rfl

@[simp] theorem inv_label (a : LabeledTranslation Q F) (p : Q) :
    a⁻¹.label p = (a.label (p * a.shift⁻¹))⁻¹ := rfl

instance : Group (LabeledTranslation Q F) :=
  Group.ofLeftAxioms
    (by intro a b c; ext p <;> simp [mul_assoc])
    (by intro a; ext p <;> simp)
    (by intro a; ext p <;> simp)

def shiftHom : LabeledTranslation Q F →* Q where
  toFun := shift
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Translation with all labels equal to the identity. -/
def trivial : Q →* LabeledTranslation Q F where
  toFun a := ⟨a, fun _ => 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext p <;> simp

@[simp] theorem trivial_shift (a : Q) : (trivial (F := F) a).shift = a := rfl

@[simp] theorem trivial_label (a p : Q) : (trivial (F := F) a).label p = 1 := rfl

/-- Conjugate a trivial translation by a position-dependent change of
labels. The two middle factors telescope under composition. -/
def withGauge (t : Q → F) : Q →* LabeledTranslation Q F where
  toFun a := ⟨a, fun p => (t p)⁻¹ * t (p * a)⟩
  map_one' := by ext p <;> simp
  map_mul' a b := by
    ext p
    · rfl
    · change (t p)⁻¹ * t (p * (a * b)) =
        ((t p)⁻¹ * t (p * a)) * ((t (p * a))⁻¹ * t (p * a * b))
      simp [mul_assoc]

@[simp] theorem withGauge_shift (t : Q → F) (a : Q) :
    (withGauge t a).shift = a := rfl

@[simp] theorem withGauge_label (t : Q → F) (a p : Q) :
    (withGauge t a).label p = (t p)⁻¹ * t (p * a) := rfl

end LabeledTranslation
end Cursor

section Star

variable {ι : Type v} {C : Type u} {P E : ι → Type u}
  [Group C] [∀ i, Group (P i)] [∀ i, Group (E i)]
  {Q : Type w} [Group Q]
  {c : ∀ i, E i →* C} {l : ∀ i, E i →* P i}

variable (q : StarAmalgam c l →* Q)

/-- The finite quotient image of an edge subgroup. -/
def edgeImage (i : ι) : Subgroup Q :=
  ((q.comp (center c l)).comp (c i)).range

theorem edgeImage_eq_leaf (i : ι) :
    edgeImage q i = ((q.comp (leaf c l i)).comp (l i)).range := by
  simp only [edgeImage, MonoidHom.comp_assoc, center_comp_eq_leaf_comp]

/-- A generator for each quotient coset of an edge subgroup, with the
different edge types kept disjoint. -/
abbrev EdgeCoset := Σ i : ι, Q ⧸ edgeImage q i

def edgeCoset (i : ι) (p : Q) : EdgeCoset q := ⟨i, (p : Q ⧸ edgeImage q i)⟩

theorem edgeCoset_eq_iff (i : ι) (p r : Q) :
    edgeCoset q i p = edgeCoset q i r ↔ p⁻¹ * r ∈ edgeImage q i := by
  simpa only [edgeCoset, Sigma.mk.inj_iff, true_and, heq_eq_eq] using
    (QuotientGroup.eq : (p : Q ⧸ edgeImage q i) = r ↔ p⁻¹ * r ∈ edgeImage q i)

theorem edgeCoset_mul_eq_iff (i : ι) (p r : Q) :
    edgeCoset q i p = edgeCoset q i (p * r) ↔ r ∈ edgeImage q i := by
  rw [edgeCoset_eq_iff, ← mul_assoc, inv_mul_cancel, one_mul]

theorem leafTranslation_agrees (i : ι) :
    ((LabeledTranslation.trivial (F := FreeGroup (EdgeCoset q))).comp (q.comp (center c l))).comp (c i) =
      ((LabeledTranslation.withGauge (FreeGroup.of ∘ edgeCoset q i)).comp
        (q.comp (leaf c l i))).comp (l i) := by
  apply MonoidHom.ext
  intro e
  have he : center c l (c i e) = leaf c l i (l i e) :=
    DFunLike.congr_fun (center_comp_eq_leaf_comp c l i) e
  apply LabeledTranslation.ext
  · simp [he]
  · funext p
    change 1 = (FreeGroup.of (edgeCoset q i p))⁻¹ *
      FreeGroup.of (edgeCoset q i (p * q (leaf c l i (l i e))))
    have mem : q (leaf c l i (l i e)) ∈ edgeImage q i := by
      rw [edgeImage_eq_leaf]
      exact ⟨e, rfl⟩
    rw [← (edgeCoset_mul_eq_iff q i _ _).mpr mem, inv_mul_cancel]

/-- The cocycle on the star obtained by labelling each leaf passage by the
incoming and outgoing edge cosets. -/
def quotientTranslation : StarAmalgam c l →* LabeledTranslation Q (FreeGroup (EdgeCoset q)) :=
  lift c l (LabeledTranslation.trivial.comp (q.comp (center c l)))
    (fun i => (LabeledTranslation.withGauge (FreeGroup.of ∘ edgeCoset q i)).comp
      (q.comp (leaf c l i))) (leafTranslation_agrees q)

@[simp] theorem quotientTranslation_center (x : C) :
    quotientTranslation q (center c l x) =
      LabeledTranslation.trivial (q (center c l x)) := by
  simp [quotientTranslation]

@[simp] theorem quotientTranslation_leaf (i : ι) (x : P i) :
    quotientTranslation q (leaf c l i x) =
      LabeledTranslation.withGauge (FreeGroup.of ∘ edgeCoset q i) (q (leaf c l i x)) := by
  simp [quotientTranslation]

@[simp] theorem quotientTranslation_shift (g : StarAmalgam c l) :
    (quotientTranslation q g).shift = q g := by
  have he : LabeledTranslation.shiftHom.comp (quotientTranslation q) = q := by
    apply hom_ext c l
    · ext x
      simp [LabeledTranslation.shiftHom]
    · intro i
      ext x
      simp [LabeledTranslation.shiftHom]
  exact DFunLike.congr_fun he g

/-- On the kernel of the quotient map the label at one is multiplicative. -/
def kernelLabel : q.ker →* FreeGroup (EdgeCoset q) where
  toFun g := (quotientTranslation q g.1).label 1
  map_one' := by simp
  map_mul' a b := by
    change (quotientTranslation q (a.1 * b.1)).label 1 =
      (quotientTranslation q a.1).label 1 * (quotientTranslation q b.1).label 1
    have ha : q a.1 = 1 := a.2
    rw [map_mul, LabeledTranslation.mul_label, quotientTranslation_shift, ha, mul_one]

section BinaryWords

private abbrev BinaryLetter (i : ι) := Sigma (PairVertex C (P i))

private def binaryLetterValue (i : ι) : BinaryLetter (C := C) (P := P) i → StarAmalgam c l
  | ⟨false, x⟩ => center c l x
  | ⟨true, x⟩ => leaf c l i x

private theorem binaryLetterValue_eq (i : ι) (x : BinaryLetter (C := C) (P := P) i) :
    binaryLetterValue (c := c) (l := l) i x =
      PushoutI.of (φ := centerInBinary c l) i (PushoutI.of (φ := pairEdge (c i) (l i)) x.1 x.2) := by
  obtain ⟨b, x⟩ := x
  cases b
  · exact (DFunLike.congr_fun (center_factor c l i) x).symm
  · rfl

/-- Write a negative and a positive generator for the two edge cosets
visited by each leaf letter. A central letter only moves the position. -/
private def encodeBinary (i : ι) (p : Q) :
    List (BinaryLetter (C := C) (P := P) i) → List (EdgeCoset q × Bool)
  | [] => []
  | ⟨false, x⟩ :: rest =>
      encodeBinary i (p * q (center c l x)) rest
  | ⟨true, x⟩ :: rest =>
      let next := p * q (leaf c l i x)
      (edgeCoset q i p, false) :: (edgeCoset q i next, true) :: encodeBinary i next rest

private theorem encodeBinary_value (i : ι) (p : Q)
    (xs : List (BinaryLetter (C := C) (P := P) i)) :
    (quotientTranslation q (xs.map (binaryLetterValue (c := c) (l := l) i)).prod).label p =
      FreeGroup.mk (encodeBinary q i p xs) := by
  induction xs generalizing p with
  | nil => simp [encodeBinary, FreeGroup.one_eq_mk]
  | cons x xs ih =>
    obtain ⟨b, x⟩ := x
    cases b
    · change C at x
      simp [binaryLetterValue, encodeBinary, ih]
    · change P i at x
      rw [List.map_cons, List.prod_cons, map_mul, LabeledTranslation.mul_label,
        quotientTranslation_shift, ih]
      change (quotientTranslation q (leaf c l i x)).label p * _ = _
      rw [quotientTranslation_leaf, LabeledTranslation.withGauge_label]
      change (FreeGroup.mk [(edgeCoset q i p, false)] *
          FreeGroup.mk [(edgeCoset q i (p * q (leaf c l i x)), true)]) *
            FreeGroup.mk (encodeBinary q i (p * q (leaf c l i x)) xs) =
        FreeGroup.mk (encodeBinary q i p (⟨true, x⟩ :: xs))
      rfl

private theorem encodeBinary_left_index (i : ι) (p : Q) (xs)
    (a : EdgeCoset q × Bool) (ha : a ∈ encodeBinary q i p xs) : a.1.1 = i := by
  induction xs generalizing p with
  | nil => simp [encodeBinary] at ha
  | cons x xs ih =>
    obtain ⟨b, x⟩ := x
    cases b
    · exact ih _ ha
    · change a ∈ (edgeCoset q i p, false) ::
        (edgeCoset q i (p * q (leaf c l i x)), true) :: _ at ha
      rcases List.mem_cons.mp ha with h | h
      · rw [h]; rfl
      rcases List.mem_cons.mp h with h | h
      · rw [h]; rfl
      exact ih _ h

private theorem encodeBinary_eq_nil_iff (i : ι) (p : Q) (xs) :
    encodeBinary q i p xs = [] ↔ ∀ x ∈ xs, (x : BinaryLetter (C := C) (P := P) i).1 = false := by
  induction xs generalizing p with
  | nil => simp [encodeBinary]
  | cons x xs ih =>
    obtain ⟨b, x⟩ := x
    cases b
    · simp [encodeBinary, ih]
    · simp [encodeBinary]

private theorem quotient_center_nonedge (hc : Function.Injective (q.comp (center c l)))
    (i : ι) (z : C) (hz : z ∉ (c i).range) : q (center c l z) ∉ edgeImage q i := by
  rintro ⟨e, he⟩
  exact hz ⟨e, hc he⟩

private theorem quotient_leaf_nonedge (hl : ∀ i, Function.Injective (q.comp (leaf c l i)))
    (i : ι) (z : P i) (hz : z ∉ (l i).range) : q (leaf c l i z) ∉ edgeImage q i := by
  rw [edgeImage_eq_leaf]
  rintro ⟨e, he⟩
  exact hz ⟨e, hl i he⟩

private theorem encodeBinary_reduced
    (hc : Function.Injective (q.comp (center c l)))
    (hl : ∀ i, Function.Injective (q.comp (leaf c l i)))
    (i : ι) (p : Q) (xs : List (BinaryLetter (C := C) (P := P) i))
    (halt : xs.IsChain (fun x y => x.1 ≠ y.1))
    (hn : ∀ x ∈ xs, x.2 ∉ (pairEdge (c i) (l i) x.1).range) :
    FreeGroup.IsReduced (encodeBinary q i p xs) := by
  induction xs generalizing p with
  | nil => simp [encodeBinary]
  | cons x xs ih =>
    have htail (p : Q) := ih p halt.tail (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    obtain ⟨b, x⟩ := x
    cases b
    · exact htail _
    · change P i at x
      let r := p * q (leaf c l i x)
      have hpr : edgeCoset q i p ≠ edgeCoset q i r :=
        fun he => quotient_leaf_nonedge q hl i x (hn ⟨true, x⟩ List.mem_cons_self)
          ((edgeCoset_mul_eq_iff q i _ _).mp he)
      change FreeGroup.IsReduced
        ((edgeCoset q i p, false) :: (edgeCoset q i r, true) :: encodeBinary q i r xs)
      rw [FreeGroup.isReduced_cons_cons]
      refine ⟨fun he => (hpr he).elim, List.IsChain.cons (htail r) ?_⟩
      intro y hy he
      cases xs with
      | nil => simp [encodeBinary] at hy
      | cons z zs =>
        obtain ⟨bz, z⟩ := z
        cases bz
        · change C at z
          cases zs with
          | nil => simp [encodeBinary] at hy
          | cons a rest =>
            obtain ⟨ba, a⟩ := a
            cases ba
            · exact (halt.tail.rel rfl).elim
            · have hz : z ∉ (c i).range := hn ⟨false, z⟩ (by simp)
              have hy' : y = (edgeCoset q i (r * q (center c l z)), false) := by
                simpa [encodeBinary, eq_comm] using hy
              exact (quotient_center_nonedge q hc i z hz
                ((edgeCoset_mul_eq_iff q i _ _).mp (by simpa only [hy'] using he))).elim
        · exact (halt.rel rfl).elim

private theorem normalWord_letters_nonedge {B : Type*} {D : ι → Type*}
    [Group B] [∀ i, Group (D i)] {φ : ∀ i, B →* D i}
    {d : PushoutI.NormalWord.Transversal φ} (w : PushoutI.NormalWord d) :
    PushoutI.Reduced φ w.toWord := by
  rintro ⟨i, x⟩ hx hrange
  have hxT := w.normalized i x hx
  have h₁ := (d.compl i).equiv_snd_eq_self_of_mem_of_one_mem (one_mem _) hxT
  have h₂ := (d.compl i).equiv_snd_eq_one_of_mem_of_one_mem (d.one_mem i) hrange
  exact w.ne_one ⟨i, x⟩ hx (congrArg Subtype.val (h₁.symm.trans h₂))

private theorem binary_pushout_reduced_nonempty_of_not_center
    (i : ι) {d : PushoutI.NormalWord.Transversal (pairEdge (c i) (l i))}
    (w : PushoutI.NormalWord d)
    (h : w.prod ∉ (centerInBinary c l i).range) (p : Q) :
    encodeBinary q i p w.toWord.toList ≠ [] := by
  intro he
  have he' := (encodeBinary_eq_nil_iff q i p _).mp he
  apply h
  rw [PushoutI.NormalWord.prod]
  refine (centerInBinary c l i).range.mul_mem ?_ ?_
  · exact ⟨c i w.head, PushoutI.of_apply_eq_base _ _ _⟩
  · rw [CoprodI.Word.prod, map_list_prod, List.map_map]
    apply (centerInBinary c l i).range.list_prod_mem
    intro x hx
    obtain ⟨⟨b, a⟩, ha, rfl⟩ := List.mem_map.mp hx
    have hb : b = false := he' ⟨b, a⟩ ha
    subst b
    exact ⟨a, (PushoutI.ofCoprodI_of false a).symm⟩

private theorem binaryValue_prod (i : ι) (w : CoprodI.Word (PairVertex C (P i))) :
    (w.toList.map (binaryLetterValue (c := c) (l := l) i)).prod =
      PushoutI.of (φ := centerInBinary c l) i
        (PushoutI.ofCoprodI (φ := pairEdge (c i) (l i)) w.prod) := by
  simp only [CoprodI.Word.prod, map_list_prod, List.map_map, Function.comp_def,
    PushoutI.ofCoprodI_of]
  congr 1
  exact List.map_congr_left (fun x _ => binaryLetterValue_eq i x)

private theorem binaryBase_eq (i : ι) (e : E i) :
    PushoutI.of (φ := centerInBinary c l) i (PushoutI.base (pairEdge (c i) (l i)) e) =
      center c l (c i e) := by
  rw [← PushoutI.of_apply_eq_base _ false]
  exact (binaryLetterValue_eq i ⟨false, c i e⟩).symm

variable (d : ∀ i, PushoutI.NormalWord.Transversal (pairEdge (c i) (l i)))

private noncomputable def encodeBinaryGroup (i : ι) (p : Q) (g : BinaryAmalgam c l i) :
    List (EdgeCoset q × Bool) := by
  classical
  let w := PushoutI.NormalWord.equiv (d := d i) g
  exact encodeBinary q i (p * q (center c l (c i w.head))) w.toWord.toList

private theorem encodeBinaryGroup_value (i : ι) (p : Q) (g : BinaryAmalgam c l i) :
    (quotientTranslation q (PushoutI.of (φ := centerInBinary c l) i g)).label p =
      FreeGroup.mk (encodeBinaryGroup q d i p g) := by
  classical
  let w := PushoutI.NormalWord.equiv (d := d i) g
  have hw : w.prod = g := (PushoutI.NormalWord.equiv (d := d i)).left_inv g
  conv_lhs => rw [← hw, PushoutI.NormalWord.prod, map_mul, binaryBase_eq,
    ← binaryValue_prod, map_mul, LabeledTranslation.mul_label, quotientTranslation_shift,
    quotientTranslation_center, LabeledTranslation.trivial_label, one_mul]
  exact encodeBinary_value q i _ w.toWord.toList

private theorem encodeBinaryGroup_reduced
    (hc : Function.Injective (q.comp (center c l)))
    (hl : ∀ i, Function.Injective (q.comp (leaf c l i)))
    (i : ι) (p : Q) (g : BinaryAmalgam c l i) :
    FreeGroup.IsReduced (encodeBinaryGroup q d i p g) := by
  classical
  let w := PushoutI.NormalWord.equiv (d := d i) g
  exact encodeBinary_reduced q hc hl i _ w.toWord.toList w.chain_ne (normalWord_letters_nonedge w)

private theorem encodeBinaryGroup_nonempty
    (i : ι) (p : Q) (g : BinaryAmalgam c l i) (hg : g ∉ (centerInBinary c l i).range) :
    encodeBinaryGroup q d i p g ≠ [] := by
  classical
  let w := PushoutI.NormalWord.equiv (d := d i) g
  have hw : w.prod = g := (PushoutI.NormalWord.equiv (d := d i)).left_inv g
  exact binary_pushout_reduced_nonempty_of_not_center q i w (hw.symm ▸ hg) _

private theorem encodeBinaryGroup_index
    (i : ι) (p : Q) (g : BinaryAmalgam c l i) (a : EdgeCoset q × Bool)
    (ha : a ∈ encodeBinaryGroup q d i p g) : a.1.1 = i :=
  encodeBinary_left_index q i _ _ a ha

end BinaryWords

section OuterWords

variable (d : ∀ i, PushoutI.NormalWord.Transversal (pairEdge (c i) (l i)))

private noncomputable def encodeOuter (p : Q) : List (Σ i, BinaryAmalgam c l i) → List (EdgeCoset q × Bool)
  | [] => []
  | ⟨i, g⟩ :: xs =>
    encodeBinaryGroup q d i p g ++
      encodeOuter (p * q (PushoutI.of (φ := centerInBinary c l) i g)) xs

private theorem encodeOuter_value (p : Q) (w : List (Σ i, BinaryAmalgam c l i)) :
    (quotientTranslation q (w.map (fun x => PushoutI.of (φ := centerInBinary c l) x.1 x.2)).prod).label p =
      FreeGroup.mk (encodeOuter q d p w) := by
  induction w generalizing p with
  | nil => simp [encodeOuter, FreeGroup.one_eq_mk]
  | cons x xs ih =>
    obtain ⟨i, g⟩ := x
    simp [encodeOuter, encodeBinaryGroup_value q d, ih]

private theorem encodeOuter_reduced
    (hc : Function.Injective (q.comp (center c l)))
    (hl : ∀ i, Function.Injective (q.comp (leaf c l i)))
    (p : Q) (w : List (Σ i, BinaryAmalgam c l i))
    (halt : w.IsChain (fun a b => a.1 ≠ b.1))
    (hn : ∀ x ∈ w, x.2 ∉ (centerInBinary c l x.1).range) :
    FreeGroup.IsReduced (encodeOuter q d p w) := by
  induction w generalizing p with
  | nil => simp [encodeOuter]
  | cons x xs ih =>
    obtain ⟨i, g⟩ := x
    let r := p * q (PushoutI.of (φ := centerInBinary c l) i g)
    have htail := ih r halt.tail (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    change FreeGroup.IsReduced (encodeBinaryGroup q d i p g ++ encodeOuter q d r xs)
    apply List.IsChain.append (encodeBinaryGroup_reduced q d hc hl i p g) htail
    intro x hx y hy he
    have xi := encodeBinaryGroup_index q d i p g x (List.mem_of_mem_getLast? hx)
    cases xs with
    | nil => simp [encodeOuter] at hy
    | cons z zs =>
      obtain ⟨j, k⟩ := z
      have hnonempty := encodeBinaryGroup_nonempty q d j r k (hn ⟨j, k⟩ (by simp))
      change y ∈ (encodeBinaryGroup q d j r k ++ _).head? at hy
      rw [List.head?_append_of_ne_nil _ hnonempty] at hy
      have yj := encodeBinaryGroup_index q d j r k y (List.mem_of_mem_head? hy)
      exact (halt.rel (xi.symm.trans ((congrArg Sigma.fst he).trans yj))).elim

private theorem encodeOuter_eq_nil
    (p : Q) (w : List (Σ i, BinaryAmalgam c l i))
    (hn : ∀ x ∈ w, x.2 ∉ (centerInBinary c l x.1).range)
    (he : encodeOuter q d p w = []) : w = [] := by
  cases w with
  | nil => rfl
  | cons x xs =>
    obtain ⟨i, g⟩ := x
    have he' : encodeBinaryGroup q d i p g = [] := (List.append_eq_nil_iff.mp he).1
    exact (encodeBinaryGroup_nonempty q d i p g (hn ⟨i, g⟩ List.mem_cons_self) he').elim

private theorem outerNormalWord_label
    {t : PushoutI.NormalWord.Transversal (centerInBinary c l)}
    (p : Q) (w : PushoutI.NormalWord t) :
    (quotientTranslation q w.prod).label p =
      FreeGroup.mk (encodeOuter q d (p * q (center c l w.head)) w.toWord.toList) := by
  rw [PushoutI.NormalWord.prod]
  change (quotientTranslation q (center c l w.head * PushoutI.ofCoprodI w.toWord.prod)).label p = _
  rw [map_mul, LabeledTranslation.mul_label, quotientTranslation_shift,
    quotientTranslation_center, LabeledTranslation.trivial_label, one_mul]
  exact (by
    simpa only [CoprodI.Word.prod, map_list_prod, List.map_map, Function.comp_def,
      PushoutI.ofCoprodI_of] using encodeOuter_value q d (p * q (center c l w.head)) w.toWord.toList)

/-- A quotient faithful on all vertices has a kernel which embeds in a free
group. The reduced word of a noncentral element produces a nonempty reduced
word in the edge cosets. -/
theorem kernelLabel_injective
    (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i))
    (hqC : Function.Injective (q.comp (center c l)))
    (hqP : ∀ i, Function.Injective (q.comp (leaf c l i))) :
    Function.Injective (kernelLabel q) := by
  classical
  have he (i : ι) : ∀ b, Function.Injective (pairEdge (c i) (l i) b)
    | false => hc i
    | true => hl i
  let d (i : ι) := (PushoutI.NormalWord.transversal_nonempty _ (he i)).some
  let t := (PushoutI.NormalWord.transversal_nonempty (centerInBinary c l)
    (fun i => PushoutI.of_injective (he i) false)).some
  apply (injective_iff_map_eq_one (kernelLabel q)).2
  intro g hg
  let w := PushoutI.NormalWord.equiv (d := t) g.1
  have hw : w.prod = g.1 := (PushoutI.NormalWord.equiv (d := t)).left_inv g.1
  have hred := normalWord_letters_nonedge w
  have hlabel : (quotientTranslation q w.prod).label 1 = 1 := by
    rw [hw]
    exact hg
  rw [outerNormalWord_label q d] at hlabel
  have hsmall := encodeOuter_reduced q d hqC hqP (1 * q (center c l w.head)) w.toWord.toList w.chain_ne hred
  rw [FreeGroup.one_eq_mk] at hlabel
  have hzero := FreeGroup.reduce.sound hlabel
  rw [hsmall.reduce_eq] at hzero
  have hnil := encodeOuter_eq_nil q d (1 * q (center c l w.head)) _ hred hzero
  have hc' : center c l w.head = g.1 := by
    rw [← hw, PushoutI.NormalWord.prod]
    simp [center, CoprodI.Word.prod, hnil]
  have hw1 : w.head = 1 := hqC (by simp [hc', show q g.1 = 1 from g.2])
  apply Subtype.ext
  change g.1 = 1
  simpa only [hw1, map_one] using hc'.symm

/-- A quotient faithful on its vertex groups has a free kernel. -/
theorem isFreeGroup_ker
    (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i))
    (hqC : Function.Injective (q.comp (center c l)))
    (hqP : ∀ i, Function.Injective (q.comp (leaf c l i))) : IsFreeGroup q.ker := by
  let e := MonoidHom.ofInjective (kernelLabel_injective q hc hl hqC hqP)
  exact IsFreeGroup.ofMulEquiv e.symm

/-- Induction along the central and leaf subgroups and multiplication. -/
@[elab_as_elim]
theorem induction_on_vertex {motive : StarAmalgam c l → Prop}
    (g : StarAmalgam c l) (hC : ∀ x, motive (center c l x))
    (hP : ∀ i x, motive (leaf c l i x))
    (hMul : ∀ g h, motive g → motive h → motive (g * h)) : motive g := by
  induction g using PushoutI.induction_on with
  | of i b =>
    induction b using PushoutI.induction_on with
    | of j y =>
      cases j
      · change C at y
        rw [← binaryLetterValue_eq i ⟨false, y⟩]
        exact hC y
      · exact hP i y
    | base e => simpa only [binaryBase_eq] using hC (c i e)
    | mul x y hx hy => rw [map_mul]; exact hMul _ _ hx hy
  | base x => exact hC x
  | mul x y hx hy => exact hMul x y hx hy

/-- The vertex groups generate the star. -/
theorem closure_vertices_eq_top :
    Subgroup.closure ((Set.range (center c l)) ∪ ⋃ i, Set.range (leaf c l i)) =
      (⊤ : Subgroup (StarAmalgam c l)) := by
  let S := Subgroup.closure ((Set.range (center c l)) ∪ ⋃ i, Set.range (leaf c l i))
  apply top_unique
  intro g _
  exact induction_on_vertex (motive := fun g => g ∈ S) g
    (fun x => Subgroup.subset_closure (Or.inl ⟨x, rfl⟩))
    (fun i x => Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, x, rfl⟩)))
    (fun _ _ => S.mul_mem)

/-- A finite star of finite groups is finitely generated. -/
theorem finitelyGenerated [Finite ι] [Finite C] [∀ i, Finite (P i)] :
    Group.FG (StarAmalgam c l) :=
  Group.fg_iff.mpr ⟨_, closure_vertices_eq_top,
    (Set.finite_range _).union (Set.finite_iUnion (fun _ => Set.finite_range _))⟩

/-- A finite star of finite groups has a finite-index normal free subgroup. -/
theorem exists_normal_finiteIndex_free [Finite ι] [Finite C] [∀ i, Finite (P i)]
    (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i)) :
    ∃ N : Subgroup (StarAmalgam c l), N.Normal ∧ N.FiniteIndex ∧ IsFreeGroup N := by
  obtain ⟨Q, _, _, q, hqC, hqP⟩ := exists_finite_hom_injective_vertices c l hc hl
  exact ⟨q.ker, inferInstance, inferInstance, isFreeGroup_ker q hc hl hqC hqP⟩

end OuterWords

end Star

end RamseyGroups.Transfer.StarAmalgam
