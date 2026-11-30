module

public import Groups.Development.InsertDiagonal
public import Groups.Development.LabelledMap
public import Groups.Development.ReplacementLabels

@[expose] public section

/-! Ordered face boundaries and a single step of filling an exposed polygon. -/

namespace RamseyGroups.DartMap

open Equiv Equiv.Perm

variable {A : Type*}

/-- An enumeration of one face in its cyclic order. -/
structure FaceBoundary (face : Perm A) (darts : List A) : Prop where
  nodup : darts.Nodup
  nonempty : darts ≠ []
  chain : darts.IsChain (fun a b => face a = b)
  closes : ∀ a ∈ darts.getLast?, ∀ b ∈ darts.head?, face a = b

namespace FaceBoundary

variable {face : Perm A} {darts : List A}

theorem face_mem (h : FaceBoundary face darts) {a : A} (ha : a ∈ darts) :
    face a ∈ darts := by
  obtain ⟨prior, rest, rfl⟩ := List.mem_iff_append.mp ha
  cases rest with
  | nil =>
    have hn : prior ++ [a] ≠ [] := by simp
    have he := h.closes a (by simp) _ (List.head_mem_head? hn)
    rw [he]
    exact List.head_mem hn
  | cons b rest =>
    have he := (List.isChain_append_cons_cons.mp h.chain).2.1
    rw [he]
    exact List.mem_append_right _ (by simp)

private theorem sameCycle_of_chain {a : A} {xs : List A}
    (hc : (a :: xs).IsChain (fun a b => face a = b)) {b : A} (hb : b ∈ a :: xs) :
    face.SameCycle a b := by
  induction xs generalizing a with
  | nil => simpa using (List.mem_singleton.mp hb).symm.sameCycle face
  | cons c xs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact SameCycle.rfl
    · obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp hc
      exact (show face.SameCycle a c from ⟨1, by rwa [zpow_one]⟩).trans (ih ht hb)

/-- The list enumerates the whole orbit, starting from any member. -/
theorem sameCycle_iff_mem [Finite A] (h : FaceBoundary face darts) {a b : A}
    (ha : a ∈ darts) : face.SameCycle a b ↔ b ∈ darts := by
  constructor
  · intro hb
    obtain ⟨n, rfl⟩ := hb.exists_nat_pow_eq
    clear hb
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', mul_apply]
      exact h.face_mem ih
  · intro hb
    obtain ⟨d, rest, rfl⟩ := List.exists_cons_of_ne_nil h.nonempty
    exact (sameCycle_of_chain h.chain ha).symm.trans (sameCycle_of_chain h.chain hb)

private theorem move_head {a : A} {rest : List A} (h : FaceBoundary face (a :: rest)) :
    FaceBoundary face (rest ++ [a]) := by
  cases rest with
  | nil => exact h
  | cons b tail =>
    refine ⟨List.nodup_append_comm.mp h.nodup, by simp, ?_, ?_⟩
    · apply h.chain.tail.append (List.IsChain.singleton _)
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_some] at hy
      subst y
      change x ∈ (b :: tail).getLast? at hx
      exact h.closes x (by simpa only [List.getLast?_cons_cons] using hx) a (by simp)
    · intro x hx y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_some] at hx
      simp only [List.head?_append, List.head?_cons, Option.some_or, Option.mem_some] at hy
      subst x y
      exact (List.isChain_cons_cons.mp h.chain).1

/-- Changing the starting dart preserves the enumerated face. -/
theorem rotate (h : FaceBoundary face darts) (n : ℕ) : FaceBoundary face (darts.rotate n) := by
  have one {l : List A} (hl : FaceBoundary face l) : FaceBoundary face (l.rotate 1) := by
    cases l with
    | nil => exact (hl.nonempty rfl).elim
    | cons a tail => simpa using move_head hl
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← List.rotate_rotate]
    exact one ih

/-- Close a boundary arc with its one fresh dart. -/
private theorem append_fresh {new : Perm (A ⊕ Bool)} {arc : List A} {a : A} {k : Bool}
    (hn : arc.Nodup) (hlast : arc.getLast? = some a)
    (hc : arc.IsChain (fun x y => face x = y))
    (hEnd : new (.inl a) = .inr k)
    (hFirst : ∀ y ∈ arc.head?, new (.inr k) = .inl y)
    (hMid : ∀ x y, x ∈ arc → y ∈ arc → face x = y → new (.inl x) = .inl y) :
    FaceBoundary new (arc.map Sum.inl ++ [.inr k]) := by
  have hne : arc ≠ [] := fun he => by simp [he] at hlast
  refine ⟨?_, by simp, ?_, ?_⟩
  · refine List.nodup_append'.mpr ⟨hn.map Sum.inl_injective, by simp, ?_⟩
    intro z hz hz'
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz
    simp at hz'
  · apply (List.isChain_map (R := fun x y => new x = y) Sum.inl).mpr
      (hc.imp_of_mem_imp hMid) |>.append (List.IsChain.singleton _)
    intro x hx y hy
    rw [List.getLast?_map, hlast, Option.map_some, Option.mem_some] at hx
    simp only [List.head?_singleton, Option.mem_some] at hy
    subst x y
    exact hEnd
  · intro x hx y hy
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_some] at hx
    have hn' : arc.map (Sum.inl : A → A ⊕ Bool) ≠ [] := by simpa using hne
    rw [List.head?_append_of_ne_nil _ hn', List.head?_map] at hy
    obtain ⟨y', hy', rfl⟩ := Option.mem_map.mp hy
    subst x
    exact hFirst y' hy'

variable [DecidableEq A]

/-- Cutting two successor arrows splits the given boundary into exactly the
two old arcs, each closed by one of the new darts. -/
theorem diagonal {a b : A} {u v : List A}
    (h : FaceBoundary face ((u ++ [a]) ++ (v ++ [b]))) :
    FaceBoundary (diagonalFace face a b) ((u ++ [a]).map Sum.inl ++ [.inr false]) ∧
      FaceBoundary (diagonalFace face a b) ((v ++ [b]).map Sum.inl ++ [.inr true]) := by
  let l := u ++ [a]
  let r := v ++ [b]
  have hla : a ∈ l := by simp [l]
  have hrb : b ∈ r := by simp [r]
  obtain ⟨hnl, hnr, hdis⟩ := List.nodup_append'.mp h.nodup
  have hab : a ≠ b := fun he => hdis hla (he.symm ▸ hrb)
  have hln : l ≠ [] := by simp [l]
  have hrn : r ≠ [] := by simp [r]
  have hlastL : l.getLast? = some a := by simp [l]
  have hlastR : r.getLast? = some b := by simp [r]
  have hFromA (y) (hy : y ∈ r.head?) : face a = y :=
    (List.isChain_append.mp h.chain).2.2 a (by rw [hlastL]; simp) y hy
  have hFromB (y) (hy : y ∈ l.head?) : face b = y := by
    refine h.closes b ?_ y ?_
    · change b ∈ (l ++ r).getLast?
      simp [hlastR]
    · exact List.mem_head?_append_of_mem_head? hy
  have hPhiA : face a ∈ r :=
    hFromA _ (List.head_mem_head? hrn) ▸ List.head_mem hrn
  have hPhiB : face b ∈ l :=
    hFromB _ (List.head_mem_head? hln) ▸ List.head_mem hln
  refine ⟨append_fresh hnl hlastL h.chain.left_of_append (diagonalFace_first _ hab) ?_ ?_,
    append_fresh hnr hlastR h.chain.right_of_append (diagonalFace_second _ _ _) ?_ ?_⟩
  · intro y hy
    rw [diagonalFace_new_first, hFromB y hy]
  · intro x y hx hy he
    have hxa : x ≠ a := by
      intro heq
      subst x
      exact hdis hy (he ▸ hPhiA)
    have hxb : x ≠ b := fun e => hdis (e ▸ hx) hrb
    rw [diagonalFace_other _ hxa hxb, he]
  · intro y hy
    rw [diagonalFace_new_second _ hab, hFromA y hy]
  · intro x y hx hy he
    have hxa : x ≠ a := fun e => hdis hla (e ▸ hx)
    have hxb : x ≠ b := by
      intro heq
      subst x
      exact hdis (he ▸ hPhiB) hy
    rw [diagonalFace_other _ hxa hxb, he]

/-- Every old face off the split polygon keeps its old orbit. -/
theorem diagonal_sameCycle_exterior [Fintype A] {u v : List A} {a b x y : A}
    (h : FaceBoundary face ((u ++ [a]) ++ (v ++ [b])))
    (hx : x ∉ (u ++ [a]) ++ (v ++ [b])) :
    (diagonalFace face a b).SameCycle (.inl x) (.inl y) ↔ face.SameCycle x y := by
  have ha : ¬ face.SameCycle x a := fun hh =>
    hx ((h.sameCycle_iff_mem (by simp : a ∈ (u ++ [a]) ++ (v ++ [b]))).1 hh.symm)
  have hb : ¬ face.SameCycle x b := fun hh =>
    hx ((h.sameCycle_iff_mem (by simp : b ∈ (u ++ [a]) ++ (v ++ [b]))).1 hh.symm)
  rw [diagonalFace, sameCycle_insertTwoDarts_old]
  exact PermutationEuler.sameCycle_mul_swap_of_outside face ha hb

/-- Outside the split polygon, every step of the face permutation is unchanged. -/
theorem diagonal_pow_exterior [Finite A] {u v : List A} {a b x : A}
    (h : FaceBoundary face ((u ++ [a]) ++ (v ++ [b])))
    (hx : x ∉ (u ++ [a]) ++ (v ++ [b])) (n : ℕ) :
    (diagonalFace face a b ^ n) (.inl x) = .inl ((face ^ n) x) := by
  have hout (k : ℕ) : (face ^ k) x ∉ (u ++ [a]) ++ (v ++ [b]) := by
    intro hk
    have hxy : face.SameCycle x ((face ^ k) x) := ⟨k, by rw [zpow_natCast]⟩
    exact hx ((h.sameCycle_iff_mem hk).1 hxy.symm)
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', mul_apply, ih]
    apply diagonalFace_other
    · exact fun he => hout n (he.symm ▸ (by simp))
    · exact fun he => hout n (he.symm ▸ (by simp))

/-- Every dart after a split is in one of the two new faces or survives
from outside the old polygon. -/
theorem diagonal_classify [Finite A] {u v : List A} {a b : A}
    (h : FaceBoundary face ((u ++ [a]) ++ (v ++ [b]))) (d : A ⊕ Bool) :
    (diagonalFace face a b).SameCycle (.inr false) d ∨
      (diagonalFace face a b).SameCycle (.inr true) d ∨
      ∃ x, x ∉ (u ++ [a]) ++ (v ++ [b]) ∧ d = .inl x := by
  obtain ⟨hl, hr⟩ := h.diagonal
  rcases d with d | b'
  · by_cases hd : d ∈ (u ++ [a]) ++ (v ++ [b])
    · rcases List.mem_append.mp hd with hd | hd
      · exact Or.inl ((hl.sameCycle_iff_mem (by simp)).mpr
          (List.mem_append_left _ (List.mem_map_of_mem (f := Sum.inl) hd)))
      · exact Or.inr (Or.inl ((hr.sameCycle_iff_mem (by simp)).mpr
          (List.mem_append_left _ (List.mem_map_of_mem (f := Sum.inl) hd))))
    · exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
  · cases b'
    · exact Or.inl SameCycle.rfl
    · exact Or.inr (Or.inl SameCycle.rfl)

end FaceBoundary

/-- Keep the old labels and assign inverse labels to the two new darts. -/
def diagonalLabel {X : Type*} (label : A → X) (inverse : X → X) (newLabel : X) :
    A ⊕ Bool → X
  | .inl x => label x
  | .inr false => newLabel
  | .inr true => inverse newLabel

theorem diagonalLabel_flip {X : Type*} {flip : Perm A} (label : A → X) (inverse : X → X)
    (newLabel : X) (hinv : Function.Involutive inverse)
    (h : ∀ x, label (flip x) = inverse (label x)) (x : A ⊕ Bool) :
    diagonalLabel label inverse newLabel (diagonalFlip flip x) =
      inverse (diagonalLabel label inverse newLabel x) := by
  rcases x with x | b
  · exact h x
  · cases b
    · rfl
    · exact (hinv _).symm

end RamseyGroups.DartMap

namespace RamseyGroups.MultiplicationTables

open DartMap Equiv Equiv.Perm

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u} {A : Type z}
variable {T : MultiplicationTables ι G X}

/-- A valid relation at one dart of a triangular boundary gives the same
triangle condition at each of its three darts. -/
theorem faceBoundary_triangle {face : Perm A} {a b c : A} {label : A → X}
    (h : FaceBoundary face [a, b, c]) (hvalid : T.ValidMul (label a) (label b)
      (T.inverseLabel (label c))) {d : A} (hd : d ∈ [a, b, c]) :
    face (face (face d)) = d ∧ face d ≠ d ∧
      T.ValidMul (label d) (label (face d)) (T.inverseLabel (label (face (face d)))) := by
  have hab : face a = b := (List.isChain_cons_cons.mp h.chain).1
  have hbc : face b = c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h.chain).2).1
  have hca : face c = a := h.closes c (by simp) a (by simp)
  have hn : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    simpa [List.nodup_cons, List.mem_cons, and_assoc] using h.nodup
  rcases (show d = a ∨ d = b ∨ d = c by simpa using hd) with rfl | rfl | rfl
  · exact ⟨by rw [hab, hbc, hca], by rw [hab]; exact hn.1.symm,
      by rw [hab, hbc]; exact hvalid⟩
  · exact ⟨by rw [hbc, hca, hab], by rw [hbc]; exact hn.2.2.symm,
      by rw [hbc, hca]; exact hvalid.rotate_face⟩
  · exact ⟨by rw [hca, hab, hbc], by rw [hca]; exact hn.2.1,
      by rw [hca, hab]; exact hvalid.rotate_face.rotate_face⟩

/-- Cutting off a two-edge arc produces a valid triangle when its closing
label satisfies the relation with the two inherited labels. -/
theorem split_off_valid_triangle [Finite A] [DecidableEq A]
    {face : Perm A} {x a b : A} {rest : List A} {label : A → X}
    (boundary : FaceBoundary face ([x, a] ++ (rest ++ [b]))) (closing : X)
    (hvalid : T.ValidMul (label x) (label a) (T.inverseLabel closing)) :
    let next := diagonalFace face a b
    let newLabel := diagonalLabel label T.inverseLabel closing
    FaceBoundary next ((rest ++ [b]).map Sum.inl ++ [.inr true]) ∧
      (∀ d, next.SameCycle (.inr false) d →
        next (next (next d)) = d ∧ next d ≠ d ∧
          T.ValidMul (newLabel d) (newLabel (next d)) (T.inverseLabel (newLabel (next (next d))))) := by
  obtain ⟨htri, hrest⟩ :=
    (show FaceBoundary face (([x] ++ [a]) ++ (rest ++ [b])) from boundary).diagonal
  refine ⟨hrest, fun d hd => ?_⟩
  have htri' : FaceBoundary (diagonalFace face a b) [.inl x, .inl a, .inr false] := htri
  exact faceBoundary_triangle htri' hvalid ((htri'.sameCycle_iff_mem (by simp)).mp hd)

end RamseyGroups.MultiplicationTables

namespace RamseyGroups.MultiplicationTables

open DartMap Equiv Equiv.Perm PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}

/-- A labelled map with one exposed polygon in addition to the marked cap.
All faces outside the polygon and cap are valid triangles. -/
structure OpenPolygonMap (T : MultiplicationTables ι G X) (A : Type z)
    [Fintype A] [DecidableEq A] (boundary : List A) where
  flip : Perm A
  face : Perm A
  flip_involutive : Function.Involutive flip
  flip_ne : ∀ x, flip x ≠ x
  connected : ∀ x y, Reaches flip face x y
  spherical : cycleCount face + cycleCount flip + cycleCount (face * flip) = Fintype.card A + 2
  loopless : ∀ x, ¬ (face * flip).SameCycle x (flip x)
  label : A → X
  flip_label : ∀ x, label (flip x) = T.inverseLabel (label x)
  cap : A
  cap_ne : face cap ≠ cap
  cap_period : face (face cap) = cap
  cap_different : label cap ≠ T.inverseLabel (label (face cap))
  boundary_spec : FaceBoundary face boundary
  cap_exterior : cap ∉ boundary
  triangle_exterior : ∀ x, ¬ face.SameCycle cap x → x ∉ boundary →
    face (face (face x)) = x ∧ face x ≠ x ∧
      T.ValidMul (label x) (label (face x)) (T.inverseLabel (label (face (face x))))

namespace OpenPolygonMap

variable {T : MultiplicationTables ι G X} {A : Type z} [Fintype A] [DecidableEq A]

/-- Choose a different starting dart for the exposed polygon. -/
def rotate {boundary : List A} (M : OpenPolygonMap T A boundary) (n : ℕ) :
    OpenPolygonMap T A (boundary.rotate n) :=
  { M with
    boundary_spec := M.boundary_spec.rotate n
    cap_exterior := by simpa using M.cap_exterior
    triangle_exterior := fun x hx hmem => M.triangle_exterior x hx (by simpa using hmem) }

/-- Fill the final triangular region to recover a labelled map. -/
def finishTriangle {a b c : A} (M : OpenPolygonMap T A [a, b, c])
    (hvalid : T.ValidMul (M.label a) (M.label b) (T.inverseLabel (M.label c))) :
    LabelledMap T A where
  flip := M.flip
  face := M.face
  flip_involutive := M.flip_involutive
  flip_ne := M.flip_ne
  connected := M.connected
  spherical := M.spherical
  loopless := M.loopless
  label := M.label
  flip_label := M.flip_label
  cap := M.cap
  cap_ne := M.cap_ne
  cap_period := M.cap_period
  cap_different := M.cap_different
  triangle x hx := by
    by_cases h : x ∈ [a, b, c]
    · exact faceBoundary_triangle M.boundary_spec hvalid h
    · exact M.triangle_exterior x hx h

/-- Cut off a valid triangular ear, retaining the map and the residual polygon
for further cuts. The endpoints of the new side must be different vertices. -/
noncomputable def cutEar {x a b : A} {rest : List A} (M : OpenPolygonMap T A ([x, a] ++ (rest ++ [b])))
    (closing : X) (hvalid : T.ValidMul (M.label x) (M.label a) (T.inverseLabel closing))
    (hsep : ¬ (M.face * M.flip).SameCycle (M.flip a) (M.flip b)) :
    OpenPolygonMap T (A ⊕ Bool) ((rest ++ [b]).map Sum.inl ++ [.inr true]) := by
  let old := [x, a] ++ (rest ++ [b])
  let new := diagonalFace M.face a b
  let label := diagonalLabel M.label T.inverseLabel closing
  have hb : FaceBoundary M.face (([x] ++ [a]) ++ (rest ++ [b])) := M.boundary_spec
  have ha' : a ∈ [x, a] := by simp
  have hb' : b ∈ rest ++ [b] := by simp
  have hab : a ≠ b := fun he => M.boundary_spec.nodup.disjoint ha' (he.symm ▸ hb')
  have horbit : M.face.SameCycle a b := (M.boundary_spec.sameCycle_iff_mem (by simp)).mpr (by simp)
  obtain ⟨hboundary, htriangle⟩ := split_off_valid_triangle M.boundary_spec closing hvalid
  have step (d : A) (hd : d ∉ old) : new (.inl d) = .inl (M.face d) :=
    hb.diagonal_pow_exterior hd 1
  have step₂ (d : A) (hd : d ∉ old) : new (new (.inl d)) = .inl (M.face (M.face d)) :=
    hb.diagonal_pow_exterior hd 2
  have step₃ (d : A) (hd : d ∉ old) :
      new (new (new (.inl d))) = .inl (M.face (M.face (M.face d))) :=
    hb.diagonal_pow_exterior hd 3
  refine {
    flip := diagonalFlip M.flip
    face := new
    flip_involutive := diagonalFlip_involutive M.flip_involutive
    flip_ne := diagonalFlip_ne_self M.flip_ne
    connected := diagonal_connected hab M.connected
    spherical := diagonal_euler hab M.flip_involutive horbit M.spherical
    loopless := diagonal_loopless hab M.flip_involutive hsep M.loopless
    label := label
    flip_label := diagonalLabel_flip M.label T.inverseLabel closing
      T.inverseLabel_inverseLabel M.flip_label
    cap := .inl M.cap
    cap_ne := fun he => M.cap_ne (Sum.inl.inj ((step M.cap M.cap_exterior).symm.trans he))
    cap_period := by rw [step₂ M.cap M.cap_exterior, M.cap_period]
    cap_different := by rw [step M.cap M.cap_exterior]; exact M.cap_different
    boundary_spec := hboundary
    cap_exterior := ?_
    triangle_exterior := ?_
  }
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      obtain rfl := Sum.inl.inj he
      exact M.cap_exterior (List.mem_append_right _ hy)
    · simp at h
  · intro d hd hmem
    rcases hb.diagonal_classify d with hl | hr | ⟨y, hy, rfl⟩
    · exact htriangle d hl
    · exact (hmem ((hboundary.sameCycle_iff_mem (by simp)).mp hr)).elim
    · have hcap : ¬ M.face.SameCycle M.cap y := fun he =>
        hd ((hb.diagonal_sameCycle_exterior M.cap_exterior).mpr he)
      have ht := M.triangle_exterior y hcap hy
      refine ⟨?_, ?_, ?_⟩
      · rw [step₃ y hy, ht.1]
      · exact fun he => ht.2.1 (Sum.inl.inj ((step y hy).symm.trans he))
      · rw [step₂ y hy, step y hy]
        exact ht.2.2

theorem cutEar_cycleCount {x a b : A} {rest : List A}
    (M : OpenPolygonMap T A ([x, a] ++ (rest ++ [b])))
    (closing : X) (hvalid : T.ValidMul (M.label x) (M.label a) (T.inverseLabel closing))
    (hsep : ¬ (M.face * M.flip).SameCycle (M.flip a) (M.flip b)) :
    cycleCount (M.cutEar closing hvalid hsep).face = cycleCount M.face + 1 := by
  have ha : a ∈ [x, a] := by simp
  have hb : b ∈ rest ++ [b] := by simp
  have hab : a ≠ b := fun he => M.boundary_spec.nodup.disjoint ha (he.symm ▸ hb)
  exact cycleCount_diagonalFace M.face hab
    ((M.boundary_spec.sameCycle_iff_mem (List.mem_append_left _ ha)).mpr
      (List.mem_append_right _ hb))

end OpenPolygonMap

end RamseyGroups.MultiplicationTables
