module

public import Groups.Development.DartSwitch
public import Groups.Development.Connectedness

@[expose] public section

namespace RamseyGroups.MultiplicationTables

open DartMap PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}

/-- A connected spherical dart map with one marked bigon and triangular
remaining faces. The vertices are the orbits of face rotation after reversal. -/
structure LabelledMap (T : RamseyGroups.MultiplicationTables ι G X)
    (A : Type z) [Fintype A] [DecidableEq A] where
  flip : Equiv.Perm A
  face : Equiv.Perm A
  flip_involutive : Function.Involutive flip
  flip_ne : ∀ a, flip a ≠ a
  connected : ∀ a b, DartMap.Reaches flip face a b
  spherical : cycleCount face + cycleCount flip + cycleCount (face * flip) = Fintype.card A + 2
  loopless : ∀ a, ¬ (face * flip).SameCycle a (flip a)
  label : A → X
  flip_label : ∀ a, label (flip a) = T.inverseLabel (label a)
  cap : A
  cap_ne : face cap ≠ cap
  cap_period : face (face cap) = cap
  cap_different : label cap ≠ T.inverseLabel (label (face cap))
  triangle : ∀ a, ¬ face.SameCycle cap a →
    face (face (face a)) = a ∧ face a ≠ a ∧
      T.ValidMul (label a) (label (face a)) (T.inverseLabel (label (face (face a))))

namespace LabelledMap

variable {T : RamseyGroups.MultiplicationTables ι G X} {A : Type z} [Fintype A] [DecidableEq A]
variable (M : LabelledMap T A)

/-- Rotation from a dart to the next dart at its source vertex. -/
def rotation : Equiv.Perm A := M.face * M.flip

@[simp] theorem rotation_apply (a : A) : M.rotation a = M.face (M.flip a) := rfl

@[simp] theorem rotation_flip (a : A) : M.rotation (M.flip a) = M.face a := by
  rw [rotation_apply, M.flip_involutive a]

/-- The two darts of a face at a corner meet at the same vertex. -/
theorem corner_sameVertex (a : A) : M.rotation.SameCycle (M.flip a) (M.face a) :=
  ⟨1, by rw [zpow_one, M.rotation_flip]⟩

/-- Two distinct darts run in the same direction along parallel edges. -/
def Parallel (a b : A) : Prop :=
  M.rotation.SameCycle a b ∧ M.rotation.SameCycle (M.flip a) (M.flip b) ∧ a ≠ b

/-- No spoke of this source vertex borders the marked bigon. -/
def Interior (a : A) : Prop :=
  ∀ b, M.rotation.SameCycle a b → ¬ M.face.SameCycle M.cap (M.flip b)

theorem Parallel.not_flip {a b : A} (h : M.Parallel a b) : M.flip a ≠ b :=
  fun he => M.loopless a (he.symm ▸ h.1)

theorem Parallel.symm {a b : A} (h : M.Parallel a b) : M.Parallel b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Parallel.flip {a b : A} (h : M.Parallel a b) : M.Parallel (M.flip a) (M.flip b) := by
  refine ⟨h.2.1, ?_, M.flip.injective.ne h.2.2⟩
  rw [M.flip_involutive a, M.flip_involutive b]
  exact h.1

theorem cap_cycle_iff (a : A) : M.face.SameCycle M.cap a ↔ a = M.cap ∨ a = M.face M.cap := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with hn | hn
      · exact Or.inr (congrArg M.face hn)
      · exact Or.inl ((congrArg M.face hn).trans M.cap_period)
  · rintro (rfl | rfl)
    · exact (rfl : M.cap = M.cap).sameCycle M.face
    · exact ⟨1, by simp⟩

theorem interior_iff (a : A) :
    M.Interior a ↔ ¬ M.rotation.SameCycle a M.cap ∧
      ¬ M.rotation.SameCycle a (M.face M.cap) := by
  have h₀ : M.rotation.SameCycle (M.flip (M.face M.cap)) M.cap := by
    have h := M.corner_sameVertex (M.face M.cap)
    rw [M.cap_period] at h
    exact h
  have h₁ := M.corner_sameVertex M.cap
  constructor
  · intro h
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · apply h _ (ha.trans h₀.symm)
      rw [M.flip_involutive]
      exact ⟨1, by simp⟩
    · apply h _ (ha.trans h₁.symm)
      rw [M.flip_involutive]
  · rintro ⟨h₀', h₁'⟩ b hab hcap
    rcases (M.cap_cycle_iff _).mp hcap with hb | hb
    · have he := (congrArg M.flip hb)
      rw [M.flip_involutive] at he
      exact h₁' ((he ▸ hab).trans h₁)
    · have he := (congrArg M.flip hb)
      rw [M.flip_involutive] at he
      exact h₀' ((he ▸ hab).trans h₀)

theorem triangle_cycle_iff {a : A} (ha : ¬ M.face.SameCycle M.cap a) (b : A) :
    M.face.SameCycle a b ↔ b = a ∨ b = M.face a ∨ b = M.face (M.face a) := by
  have hper := (M.triangle a ha).1
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with hn | hn | hn
      · exact Or.inr (Or.inl (congrArg M.face hn))
      · exact Or.inr (Or.inr (congrArg M.face hn))
      · exact Or.inl ((congrArg M.face hn).trans hper)
  · intro hb
    rcases hb with hh | hh | hh
    · rw [hh]
    · exact ⟨1, by simpa using hh.symm⟩
    · refine ⟨2, ?_⟩
      rw [hh]
      rfl

theorem face_ne (a : A) : M.face a ≠ a := by
  by_cases ha : M.face.SameCycle M.cap a
  · rcases (M.cap_cycle_iff a).mp ha with rfl | rfl
    · exact M.cap_ne
    · rw [M.cap_period]
      exact M.cap_ne.symm
  · exact (M.triangle a ha).2.1

theorem triangle_second_ne {a : A} (ha : ¬ M.face.SameCycle M.cap a) :
    M.face (M.face a) ≠ a := by
  intro he
  exact M.face_ne a ((congrArg M.face he).symm.trans (M.triangle a ha).1)

theorem flip_cap_ne_face_cap : M.flip M.cap ≠ M.face M.cap := by
  intro he
  apply M.cap_different
  rw [← he, M.flip_label, T.inverseLabel_inverseLabel]

theorem cap_vertices_ne : ¬ M.rotation.SameCycle M.cap (M.face M.cap) :=
  fun h => M.loopless M.cap (h.trans (M.corner_sameVertex M.cap).symm)

end LabelledMap

namespace ShellingIncidence

variable {T : RamseyGroups.MultiplicationTables ι G X} {top bottom : X}

theorem face_cycle_data (D : T.ShellingIncidence top [bottom])
    (a : D.Dart) (ha : ¬ D.faceSuccessor.SameCycle D.topDart a) :
    D.faceSuccessor (D.faceSuccessor (D.faceSuccessor a)) = a ∧ D.faceSuccessor a ≠ a ∧
      T.ValidMul (T.dartLabel a.val) (T.dartLabel (D.faceSuccessor a).val)
        (T.inverseLabel (T.dartLabel (D.faceSuccessor (D.faceSuccessor a)).val)) := by
  classical
  have hout : D.outsideDarts ∈ D.faceDarts :=
    List.mem_append_right _ List.mem_cons_self
  have htop : D.topDart.val ∈ D.outsideDarts := List.mem_append_right _ (by simp [topDart])
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp a.prop
  have hf_or : l ∈ D.faces.map DiagramTriangle.darts ∨ l = D.outsideDarts := by
    simpa [faceDarts] using hl
  have hfm : l ∈ D.faces.map DiagramTriangle.darts := by
    rcases hf_or with hf | rfl
    · exact hf
    · exact (ha ((D.faceSuccessor_sameCycle_iff _ _).mpr ⟨_, hout, htop, hal⟩)).elim
  obtain ⟨f, hfmem, rfl⟩ := List.mem_map.mp hfm
  obtain ⟨hm, hn⟩ := D.own_faces_nodup hfmem
  let next := f.darts.formPerm
  have agree (x : D.Dart) (hx : x.val ∈ f.darts) :
      (D.faceSuccessor x).val = next x.val := D.faceSuccessor_agrees hm x hx
  have stays (x : D.Dart) (hx : x.val ∈ f.darts) :
      (D.faceSuccessor x).val ∈ f.darts := by
    rw [agree x hx]
    exact List.formPerm_apply_mem_of_mem hx
  have h₁ := agree a hal
  have h₂ := agree (D.faceSuccessor a) (stays a hal)
  have h₃ := agree (D.faceSuccessor (D.faceSuccessor a)) (stays _ (stays a hal))
  have hfirst : D.faceSuccessor a ≠ a := by
    intro he
    have hh := congrArg Subtype.val he
    rw [h₁] at hh
    exact (List.formPerm_apply_mem_ne_self_iff _ hn a.val hal).mpr
      (by rw [f.darts_length]; decide) hh
  have hpow := List.formPerm_pow_length_eq_one_of_nodup f.darts hn
  rw [f.darts_length] at hpow
  have hper : D.faceSuccessor (D.faceSuccessor (D.faceSuccessor a)) = a := by
    apply Subtype.ext
    rw [h₃, h₂, h₁]
    change (f.darts.formPerm ^ 3) a.val = a.val
    rw [hpow]
    rfl
  refine ⟨hper, hfirst, ?_⟩
  obtain ⟨i, x, y, hx, hy, hxy⟩ := f.corner hn hal
  change T.entry i y = T.dartLabel (next a.val) at hy
  rw [← h₁] at hy
  rw [T.dartLabel_reverse] at hx hxy
  change T.entry i (x⁻¹ * y) = T.inverseLabel (T.dartLabel (next (next a.val))) at hxy
  rw [← h₁, ← h₂] at hxy
  have hx' := congrArg T.inverseLabel hx
  simp at hx'
  exact ⟨i, x⁻¹, y, hx', hy, hxy⟩

/-- A realized collision of table entries supplies a labelled spherical map
whose cap is the original bigon. -/
noncomputable def toLabelledMap (D : T.ShellingIncidence top [bottom]) [DecidableEq D.Dart]
    (he : D.vertexCount + D.faces.length = D.edges.length + 1) (hne : top ≠ bottom) :
    LabelledMap T D.Dart := by
  classical
  let e := D.lower.exists_singleton.choose
  have hel : e.label = bottom := D.lower.exists_singleton.choose_spec.2.2.1
  have hl : D.lower.edges = [e] := D.lower.exists_singleton.choose_spec.2.2.2
  have hout_eq : D.outsideDarts = [.forward e, .backward D.topEdge] := by
    simp [outsideDarts, hl]
  have hout : D.outsideDarts ∈ D.faceDarts :=
    List.mem_append_right _ List.mem_cons_self
  let b : D.Dart := ⟨.forward e,
    List.mem_flatten_of_mem hout (by simp [hout_eq])⟩
  have htop : D.topDart.val ∈ D.outsideDarts := List.mem_append_right _ (by simp [topDart])
  have hb : b.val ∈ D.outsideDarts := by simp [b, hout_eq]
  have hTo : D.faceSuccessor D.topDart = b := by
    apply Subtype.ext
    have h := D.faceSuccessor_agrees hout D.topDart htop
    rw [hout_eq, List.formPerm_pair] at h
    simpa [topDart, b, Equiv.swap_apply_right] using h
  have hFrom : D.faceSuccessor b = D.topDart := by
    apply Subtype.ext
    have h := D.faceSuccessor_agrees hout b hb
    rw [hout_eq, List.formPerm_pair] at h
    simpa [topDart, b, Equiv.swap_apply_left] using h
  refine {
    flip := D.edgeFlip
    face := D.faceSuccessor
    flip_involutive := fun a => Subtype.ext (DiagramDart.reverse_involutive a.val)
    flip_ne := D.edgeFlip_ne
    connected := fun x y => Relation.EqvGen.mono (r := D.DartStep) (fun _ _ h => Or.symm h)
      x y (D.darts_connected x y)
    spherical := ?_
    loopless := ?_
    label := fun a => T.dartLabel a.val
    flip_label := fun a => T.dartLabel_reverse a.val
    cap := D.topDart
    cap_ne := ?_
    cap_period := by rw [hTo, hFrom]
    cap_different := ?_
    triangle := D.face_cycle_data }
  · have hvertex : cycleCount D.vertexRotation = D.vertexCount := by
      rw [cycleCount_eq_card_orbits]
      have hi : Function.Injective D.rotationSource := by
        intro x y heq
        refine Quotient.inductionOn₂ x y (fun x y h => ?_) heq
        exact Quotient.sound ((D.rotation_cycle_eq_source he x y).mpr (congrArg Fin.val h))
      rw [Nat.card_congr (Equiv.ofBijective D.rotationSource ⟨hi, D.rotationSource_onto⟩),
        Nat.card_fin]
    change cycleCount D.faceSuccessor + cycleCount D.edgeFlip + cycleCount D.vertexRotation = _
    rw [hvertex, D.cycleCount_faceSuccessor, D.cycleCount_edgeFlip, D.card_dart]
    omega
  · intro a ha
    have hh := (D.rotation_cycle_eq_source he a (D.edgeFlip a)).mp ha
    rw [D.edgeFlip_source] at hh
    exact D.dart_source_ne_target a hh
  · intro h
    have hb' := congrArg Subtype.val (hTo.symm.trans h)
    cases hb'
  · rw [hTo]
    change T.inverseLabel D.topEdge.label ≠ T.inverseLabel e.label
    rw [D.topEndpts.2.2, hel]
    intro h
    exact hne (by simpa using congrArg T.inverseLabel h)

end ShellingIncidence

/-- A generator collision gives an abstract labelled spherical bigon. -/
theorem exists_labelledMap_of_collision {T : RamseyGroups.MultiplicationTables ι G X}
    {top bottom : X} (hne : top ≠ bottom) (h : T.generator top = T.generator bottom) :
    ∃ (A : Type u) (fin : Fintype A) (dec : DecidableEq A), Nonempty (@LabelledMap _ _ _ _ T A fin dec) := by
  classical
  obtain ⟨D, -, -, -, he, -⟩ := ShellingIncidence.bigon_of_generator_eq hne h
  exact ⟨D.Dart, inferInstance, inferInstance, ⟨D.toLabelledMap he hne⟩⟩

end RamseyGroups.MultiplicationTables
