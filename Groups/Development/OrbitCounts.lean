module

public import Groups.Development.Links
public import Groups.Development.PermutationEuler

@[expose] public section

namespace RamseyGroups.MultiplicationTables.ShellingIncidence

open RamseyGroups.PermutationEuler

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X} {top : X} {path : List X}

private theorem cycleCount_eq_list_length {A B : Type*} [Fintype A] [DecidableEq A]
    (p : Equiv.Perm A) (names : List B) (hn : names.Nodup)
    (label : A → B) (hmem : ∀ a, label a ∈ names)
    (hsame : ∀ a b, p.SameCycle a b ↔ label a = label b)
    (hsurj : ∀ b ∈ names, ∃ a, label a = b) :
    cycleCount p = names.length := by
  classical
  let f : Quotient (Equiv.Perm.SameCycle.setoid p) → {b // b ∈ names} :=
    Quotient.lift (fun a => ⟨label a, hmem a⟩) (fun a b h => Subtype.ext ((hsame a b).1 h))
  have hbij : Function.Bijective f := ⟨by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b h => ?_)
    exact Quotient.sound ((hsame a b).2 (congrArg Subtype.val h)), fun ⟨b, hb⟩ => by
      obtain ⟨a, ha⟩ := hsurj b hb
      exact ⟨Quotient.mk _ a, Subtype.ext ha⟩⟩
  let : Fintype {b // b ∈ names} :=
    Fintype.ofFinset names.toFinset (fun _ => List.mem_toFinset)
  rw [cycleCount_eq_card_orbits, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype names.toFinset (fun _ => List.mem_toFinset)).trans
    (List.toFinset_card_of_nodup hn)

private def edgeValue : DiagramDart X → DiagramEdge X
  | .forward e | .backward e => e

private theorem edgeValue_reverse (d : DiagramDart X) : edgeValue d.reverse = edgeValue d := by
  cases d <;> rfl

private theorem edgeValue_mem (D : T.ShellingIncidence top path) (d : D.Dart) :
    edgeValue d.val ∈ D.edges := by
  obtain ⟨d, hd⟩ := d
  have hm := D.face_darts_perm.mem_iff.mp hd
  cases d <;> simpa [edgeValue] using hm

private theorem edgeValue_sameCycle (D : T.ShellingIncidence top path) (a b : D.Dart) :
    D.edgeFlip.SameCycle a b ↔ edgeValue a.val = edgeValue b.val := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, edgeFlip_val, edgeValue_reverse, ih]
  · intro h
    have hh : a.val = b.val ∨ b.val = a.val.reverse := by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      cases a <;> cases b <;> simp [edgeValue, DiagramDart.reverse, eq_comm] at h ⊢ <;> exact h
    rcases hh with hr | hr
    · exact (Subtype.ext hr).sameCycle D.edgeFlip
    · exact ⟨1, by simpa only [zpow_one] using Subtype.ext hr.symm⟩

/-- Each unoriented edge gives exactly one orbit of the reversal. -/
theorem cycleCount_edgeFlip (D : T.ShellingIncidence top path) [DecidableEq D.Dart] :
    cycleCount D.edgeFlip = D.edges.length := by
  classical
  apply cycleCount_eq_list_length D.edgeFlip D.edges
    (List.Nodup.of_map _ D.idsDistinct) (fun a => edgeValue a.val)
    D.edgeValue_mem D.edgeValue_sameCycle
  intro e he
  exact ⟨⟨.forward e, D.face_darts_perm.mem_iff.mpr
    (List.mem_append_left _ (List.mem_map_of_mem he))⟩, rfl⟩

/-- Every numbered edge has exactly two darts. -/
theorem card_dart (D : T.ShellingIncidence top path) :
    Fintype.card D.Dart = 2 * D.edges.length := by
  classical
  have hcard : Fintype.card D.Dart = D.faceDarts.flatten.toFinset.card :=
    Fintype.card_of_subtype _ (fun _ => List.mem_toFinset)
  rw [hcard, List.toFinset_card_of_nodup D.face_darts_nodup, D.face_darts_perm.length_eq,
    List.length_append, List.length_map, List.length_map, Nat.two_mul]

private theorem face_eq_of_common {B : Type*} {faces : List (List B)}
    (hn : faces.flatten.Nodup) {l m : List B} (hl : l ∈ faces) (hm : m ∈ faces)
    {x : B} (hx : x ∈ l) (hy : x ∈ m) : l = m := by
  induction faces with
  | nil => simp at hl
  | cons f faces ih =>
    obtain ⟨_, hn', hdis⟩ := List.nodup_append.mp (show (f ++ faces.flatten).Nodup from hn)
    rcases List.mem_cons.mp hl with he | hl
    · subst l
      rcases List.mem_cons.mp hm with he | hm
      · exact he.symm
      · exact (hdis x hx x (List.mem_flatten_of_mem hm hy) rfl).elim
    · rcases List.mem_cons.mp hm with he | hm
      · subst m
        exact (hdis x hy x (List.mem_flatten_of_mem hl hx) rfl).elim
      · exact ih hn' hl hm

private theorem nodup_faces_of_nodup_flatten {B : Type*} {faces : List (List B)}
    (hn : faces.flatten.Nodup) (hne : ∀ l ∈ faces, l ≠ []) : faces.Nodup := by
  induction faces with
  | nil => simp
  | cons l faces ih =>
    obtain ⟨_, hn', hdis⟩ := List.nodup_append.mp (show (l ++ faces.flatten).Nodup from hn)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hn' (fun f hf => hne f (List.mem_cons_of_mem _ hf))⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l (hne l List.mem_cons_self)
    exact hdis a ha a (List.mem_flatten_of_mem hm ha) rfl

private theorem faceDarts_nonempty (D : T.ShellingIncidence top path) {l : List (DiagramDart X)}
    (hl : l ∈ D.faceDarts) : l ≠ [] := by
  have hface : l ∈ D.faces.map DiagramTriangle.darts ∨ l = D.outsideDarts := by
    simpa [faceDarts] using hl
  rcases hface with h | rfl
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    intro he
    have := f.darts_length
    rw [he] at this
    contradiction
  · simp [outsideDarts]

private noncomputable def faceValue (D : T.ShellingIncidence top path) (d : D.Dart) :
    List (DiagramDart X) :=
  (List.mem_flatten.mp d.prop).choose

private theorem faceValue_spec (D : T.ShellingIncidence top path) (d : D.Dart) :
    D.faceValue d ∈ D.faceDarts ∧ d.val ∈ D.faceValue d :=
  (List.mem_flatten.mp d.prop).choose_spec

/-- The face permutation has one orbit for each face, including the cap. -/
theorem cycleCount_faceSuccessor (D : T.ShellingIncidence top path) [DecidableEq D.Dart] :
    cycleCount D.faceSuccessor = D.faces.length + 1 := by
  classical
  have hn := nodup_faces_of_nodup_flatten D.face_darts_nodup (fun _ h => D.faceDarts_nonempty h)
  have he : cycleCount D.faceSuccessor = D.faceDarts.length := by
    refine cycleCount_eq_list_length D.faceSuccessor D.faceDarts hn D.faceValue
      (fun a => (D.faceValue_spec a).1) (fun a b => ?_) (fun l hl => ?_)
    · constructor
      · intro same
        obtain ⟨l, hl, ha, hb⟩ := (D.faceSuccessor_sameCycle_iff a b).1 same
        have h₁ := face_eq_of_common D.face_darts_nodup (D.faceValue_spec a).1 hl
          (D.faceValue_spec a).2 ha
        have h₂ := face_eq_of_common D.face_darts_nodup (D.faceValue_spec b).1 hl
          (D.faceValue_spec b).2 hb
        exact h₁.trans h₂.symm
      · intro h
        exact (D.faceSuccessor_sameCycle_iff a b).2 ⟨D.faceValue a, (D.faceValue_spec a).1,
          (D.faceValue_spec a).2, h.symm ▸ (D.faceValue_spec b).2⟩
    · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil l (D.faceDarts_nonempty hl)
      let a : D.Dart := ⟨d, List.mem_flatten_of_mem hl hd⟩
      exact ⟨a, face_eq_of_common D.face_darts_nodup (D.faceValue_spec a).1 hl
        (D.faceValue_spec a).2 hd⟩
  simpa [faceDarts] using he

end RamseyGroups.MultiplicationTables.ShellingIncidence
