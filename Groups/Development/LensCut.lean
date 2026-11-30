module

public import Groups.Development.ComponentEuler
public import Groups.Development.CapEdge
public import Groups.Development.LabelledMap
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace RamseyGroups.MultiplicationTables.LabelledMap

open DartMap PermutationEuler Relation

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : RamseyGroups.MultiplicationTables ι G X} {A : Type z} [Fintype A] [DecidableEq A]
variable (M : LabelledMap T A)

omit [Fintype A] [DecidableEq A] in
private theorem componentFace_sameCycle {flip face : Equiv.Perm A} {a : A}
    {x y : Component flip face a} :
    (componentFace flip face a).SameCycle x y ↔ face.SameCycle x.val y.val :=
  Equiv.Perm.sameCycle_subtypePerm

private noncomputable def cutWithCap {a b c : A} (h : M.Parallel a b)
    (hlabel : M.label a = M.label b)
    (hcap : Reaches (switchFlip M.flip a b) M.face c M.cap)
    (hs : let cut := switchFlip M.flip a b
      letI : Fintype (Component cut M.face c) := Fintype.ofFinite _
      cycleCount (componentFace cut M.face c) + cycleCount (componentFlip cut M.face c) +
        cycleCount (componentFace cut M.face c * componentFlip cut M.face c) =
        Fintype.card (Component cut M.face c) + 2) :
    let cut := switchFlip M.flip a b
    letI : Fintype (Component cut M.face c) := Fintype.ofFinite _
    LabelledMap T (Component cut M.face c) := by
  let cut := switchFlip M.flip a b
  letI : Fintype (Component cut M.face c) := Fintype.ofFinite _
  have hinv := switchFlip_involutive M.flip_involutive a b
  have hfixed := switchFlip_ne_self M.flip_ne a b
  have hloop := switch_loopless M.flip_involutive M.flip_ne (Parallel.not_flip M h)
    h.1 h.2.1 M.loopless
  exact {
    flip := componentFlip cut M.face c
    face := componentFace cut M.face c
    flip_involutive := componentFlip_involutive hinv c
    flip_ne := componentFlip_ne_self hfixed c
    connected := component_connected cut M.face c
    spherical := hs
    loopless := fun x hx => hloop x.val (component_rotation_sameCycle.mp hx)
    label := fun x => M.label x.val
    flip_label := fun x => switchFlip_label M.flip M.label _ M.flip_label hlabel x.val
    cap := ⟨M.cap, hcap⟩
    cap_ne := fun hx => M.cap_ne (congrArg Subtype.val hx)
    cap_period := Subtype.ext M.cap_period
    cap_different := M.cap_different
    triangle := fun x hx => by
      obtain ⟨hper, hne, hvalid⟩ := M.triangle x.val (fun hh => hx (componentFace_sameCycle.mpr hh))
      exact ⟨Subtype.ext hper, fun hh => hne (congrArg Subtype.val hh), hvalid⟩ }

private theorem component_has_face (flip face : Equiv.Perm A) (c : A) :
    letI : Fintype (Component flip face c) := Fintype.ofFinite _
    0 < cycleCount (componentFace flip face c) := by
  let : Fintype (Component flip face c) := Fintype.ofFinite _
  rw [cycleCount_eq_card_orbits, Nat.card_pos_iff]
  exact ⟨⟨Quotient.mk _ ⟨c, .refl _⟩⟩, inferInstance⟩

private theorem component_has_two_faces (flip face : Equiv.Perm A) (c x y : A)
    (hx : Reaches flip face c x) (hy : Reaches flip face c y) (hne : ¬ face.SameCycle x y) :
    letI : Fintype (Component flip face c) := Fintype.ofFinite _
    2 ≤ cycleCount (componentFace flip face c) := by
  let : Fintype (Component flip face c) := Fintype.ofFinite _
  let f : Bool → Quotient (Equiv.Perm.SameCycle.setoid (componentFace flip face c))
    | false => Quotient.mk _ ⟨x, hx⟩
    | true => Quotient.mk _ ⟨y, hy⟩
  have hdistinct : f false ≠ f true :=
    fun h => hne (componentFace_sameCycle.mp (Quotient.exact h))
  have hi : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (hdistinct h).elim
    · exact (hdistinct h.symm).elim
    · rfl
  rw [cycleCount_eq_card_orbits]
  simpa only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using
    Nat.card_le_card_of_injective f hi

/-- If a loopless labelled map has two equally labelled parallel edges,
retain the side with the original cap to obtain a strictly smaller map. -/
theorem smaller_of_equal_parallel {a b : A} (h : M.Parallel a b)
    (hlabel : M.label a = M.label b) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
      cycleCount N.face < cycleCount M.face := by
  let cut := switchFlip M.flip a b
  let : Fintype (Component cut M.face a) := Fintype.ofFinite _
  let : Fintype (Component cut M.face b) := Fintype.ofFinite _
  obtain ⟨hcover, hsep, ha, hb⟩ := switch_cut_euler M.flip_involutive M.flip_ne h.2.2
    (Parallel.not_flip M h) M.connected M.spherical h.1 h.2.1 (M.loopless a)
  have hc := componentFace_count cut M.face a b hcover hsep
  rcases hcover M.cap with hcap | hcap
  · have hp := component_has_face cut M.face b
    refine ⟨Component cut M.face a, inferInstance, inferInstance, M.cutWithCap h hlabel hcap ha, ?_⟩
    change cycleCount (componentFace cut M.face a) < cycleCount M.face
    omega
  · have hp := component_has_face cut M.face a
    refine ⟨Component cut M.face b, inferInstance, inferInstance, M.cutWithCap h hlabel hcap hb, ?_⟩
    change cycleCount (componentFace cut M.face b) < cycleCount M.face
    omega

private noncomputable def capCutSide {a b : A} (h : M.Parallel a b)
    (hlabel : M.label a ≠ M.label b)
    (hsep : ¬ Reaches (switchFlip M.flip a b) M.face a b)
    (hcap : ¬ Reaches (switchFlip M.flip a b) M.face a M.cap)
    (hs : let cut := switchFlip M.flip a b
      letI : Fintype (Component cut M.face a) := Fintype.ofFinite _
      cycleCount (componentFace cut M.face a) + cycleCount (componentFlip cut M.face a) +
        cycleCount (componentFace cut M.face a * componentFlip cut M.face a) =
        Fintype.card (Component cut M.face a) + 2) :
    let cut := switchFlip M.flip a b
    letI : Fintype (Component cut M.face a) := Fintype.ofFinite _
    LabelledMap T (Component cut M.face a ⊕ Bool) := by
  let cut := switchFlip M.flip a b
  let C := Component cut M.face a
  letI : Fintype C := Fintype.ofFinite (Component cut M.face a)
  letI : DecidableEq C := inferInstanceAs (DecidableEq (Component cut M.face a))
  let flip := componentFlip cut M.face a
  let face := componentFace cut M.face a
  let p : C := ⟨a, .refl _⟩
  let label (x : C) := M.label x.val
  have hsecond := Parallel.not_flip M h
  have hba : M.flip b ≠ a :=
    fun e => hsecond ((congrArg M.flip e).symm.trans (M.flip_involutive b))
  have hp : (flip p).val = M.flip b := switchFlip_left hba (M.flip_ne b)
  have hq : cut b = M.flip a := switchFlip_right (M.flip_ne a) hsecond
  have hqReach : Reaches cut M.face b (M.flip a) := hq ▸ reaches_flip cut M.face b
  have hinv : Function.Involutive flip :=
    componentFlip_involutive (switchFlip_involutive M.flip_involutive a b) a
  have hfixed : ∀ x, flip x ≠ x := componentFlip_ne_self (switchFlip_ne_self M.flip_ne a b) a
  have hloop (x : C) : ¬ (face * flip).SameCycle x (flip x) := fun hx =>
    switch_loopless M.flip_involutive M.flip_ne hsecond h.1 h.2.1 M.loopless x.val
      (component_rotation_sameCycle.mp hx)
  have hother (x : C) (hx : x ≠ p) (hy : x ≠ flip p) :
      label (flip x) = T.inverseLabel (label x) := by
    have hxa : x.val ≠ a := fun e => hx (Subtype.ext e)
    have hxb : x.val ≠ b := fun e =>
      hsep (Eq.mp (congrArg (Reaches cut M.face a) e) x.property)
    have hxra : x.val ≠ M.flip a := fun e =>
      hsep (.trans _ _ _ (Eq.mp (congrArg (Reaches cut M.face a) e) x.property)
        (.symm _ _ hqReach))
    have hxrb : x.val ≠ M.flip b := fun e => hy (Subtype.ext (e.trans hp.symm))
    change M.label (cut x.val) = _
    rw [switchFlip_apply_of_off_cut M.flip_involutive hxa hxb hxra hxrb]
    exact M.flip_label _
  have htriangle (x : C) : face (face (face x)) = x ∧ face x ≠ x ∧
      T.ValidMul (label x) (label (face x)) (T.inverseLabel (label (face (face x)))) := by
    have hx : ¬ M.face.SameCycle M.cap x.val := fun hx =>
      hcap (.trans _ _ _ x.property (.symm _ _ (reaches_of_face_sameCycle hx)))
    obtain ⟨hper, hne, hvalid⟩ := M.triangle x.val hx
    exact ⟨Subtype.ext hper, fun he => hne (congrArg Subtype.val he), hvalid⟩
  exact {
    flip := capFlip flip p
    face := capFace face
    flip_involutive := capFlip_involutive hinv
    flip_ne := capFlip_ne_self hfixed
    connected := capEdge_connected hinv (hfixed p) (component_connected cut M.face a)
    spherical := capEdge_euler hinv (hfixed p) hs
    loopless := capEdge_loopless hinv (hfixed p) hloop
    label := capEdgeLabel flip label T.inverseLabel p
    flip_label := capEdgeFlip_label label T.inverseLabel hinv (hfixed p)
      T.inverseLabel_inverseLabel hother
    cap := .inr false
    cap_ne := by simp
    cap_period := rfl
    cap_different := by
      change T.inverseLabel (M.label a) ≠ T.inverseLabel (T.inverseLabel (M.label (flip p).val))
      rw [hp, T.inverseLabel_inverseLabel, M.flip_label]
      have hi : Function.Involutive T.inverseLabel := T.inverseLabel_inverseLabel
      exact fun he => hlabel (hi.injective he)
    triangle := fun x hx => by
      rcases x with x | b
      · obtain ⟨hper, hne, hvalid⟩ := htriangle x
        exact ⟨congrArg Sum.inl hper, fun he => hne (Sum.inl.inj he), hvalid⟩
      · exfalso
        apply hx
        cases b
        · exact Equiv.Perm.SameCycle.rfl
        · exact ⟨1, by simp⟩ }

private theorem smaller_of_unequal_parallel_of_cap_right {a b : A} (h : M.Parallel a b)
    (hlabel : M.label a ≠ M.label b)
    (hinside : ¬ M.face.SameCycle M.cap (M.flip a) ∨ ¬ M.face.SameCycle M.cap b)
    (hcap : Reaches (switchFlip M.flip a b) M.face b M.cap) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
      cycleCount N.face < cycleCount M.face := by
  let cut := switchFlip M.flip a b
  let : Fintype (Component cut M.face a) := Fintype.ofFinite _
  let : Fintype (Component cut M.face b) := Fintype.ofFinite _
  obtain ⟨hcover, hsep, ha, _⟩ := switch_cut_euler M.flip_involutive M.flip_ne h.2.2
    (Parallel.not_flip M h) M.connected M.spherical h.1 h.2.1 (M.loopless a)
  have hcap' : ¬ Reaches cut M.face a M.cap := fun hc =>
    hsep (.trans _ _ _ hc (.symm _ _ hcap))
  have hcount := componentFace_count cut M.face a b hcover hsep
  have hc : 2 ≤ cycleCount (componentFace cut M.face b) := by
    rcases hinside with hleft | hright
    · have hq : cut b = M.flip a := switchFlip_right (M.flip_ne a) (Parallel.not_flip M h)
      exact component_has_two_faces cut M.face b M.cap (M.flip a) hcap
        (hq ▸ reaches_flip cut M.face b) hleft
    · exact component_has_two_faces cut M.face b M.cap b hcap (.refl _) hright
  refine ⟨Component cut M.face a ⊕ Bool, inferInstance, inferInstance,
    M.capCutSide h hlabel hsep hcap' ha, ?_⟩
  change cycleCount (capFace (componentFace cut M.face a)) < cycleCount M.face
  rw [cycleCount_capFace]
  omega

/-- Every parallel pair containing an edge disjoint from the cap admits
a reduction, even if the labels of its parallel edges differ. -/
theorem smaller_of_interior_parallel {a b : A} (h : M.Parallel a b)
    (hinside : ¬ M.face.SameCycle M.cap a ∧ ¬ M.face.SameCycle M.cap (M.flip a)) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
      cycleCount N.face < cycleCount M.face := by
  by_cases hl : M.label a = M.label b
  · exact M.smaller_of_equal_parallel h hl
  rcases reaches_switchFlip M.flip_involutive M.flip_ne (Parallel.not_flip M h)
      M.connected M.cap with hcap | hcap
  · exact M.smaller_of_unequal_parallel_of_cap_right (Parallel.symm M h) (Ne.symm hl)
      (Or.inr hinside.1) (switchFlip_comm M.flip a b ▸ hcap)
  · exact M.smaller_of_unequal_parallel_of_cap_right h hl (Or.inl hinside.2) hcap

end RamseyGroups.MultiplicationTables.LabelledMap
