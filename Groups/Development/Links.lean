module

public import Groups.Development.Darts
public import Groups.Development.Polygons
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

@[expose] public section

namespace RamseyGroups

universe u v w

namespace DiagramDart

variable {X : Type u}

/-- The unoriented numbered edge of a dart. -/
def edge : DiagramDart X → DiagramEdge X
  | forward e | backward e => e

@[simp] theorem edge_reverse (d : DiagramDart X) : d.reverse.edge = d.edge := by
  cases d <;> rfl

theorem eq_or_reverse_of_edge_eq {d e : DiagramDart X} (h : d.edge = e.edge) :
    d = e ∨ d = e.reverse := by
  cases d <;> cases e <;> simpa [edge, reverse] using h

end DiagramDart

namespace MultiplicationTables

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable (T : MultiplicationTables ι G X)

/-- The inverse of a label, independent of the table used to compute it. -/
noncomputable def inverseLabel (x : X) : X :=
  T.entry (T.covers x).choose (T.covers x).choose_spec.choose⁻¹

@[simp]
theorem inverseLabel_entry (i : ι) (a : G i) : T.inverseLabel (T.entry i a) = T.entry i a⁻¹ :=
  T.inv_compatible _ _ _ _ (T.covers (T.entry i a)).choose_spec.choose_spec

@[simp]
theorem inverseLabel_inverseLabel (x : X) : T.inverseLabel (T.inverseLabel x) = x := by
  obtain ⟨i, a, rfl⟩ := T.covers x
  simp

noncomputable def dartLabel : DiagramDart X → X
  | .forward e => e.label
  | .backward e => T.inverseLabel e.label

@[simp] theorem dartLabel_forward (e : DiagramEdge X) : T.dartLabel (.forward e) = e.label := rfl
@[simp] theorem dartLabel_backward (e : DiagramEdge X) :
  T.dartLabel (.backward e) = T.inverseLabel e.label := rfl

@[simp] theorem dartLabel_reverse (d : DiagramDart X) :
    T.dartLabel d.reverse = T.inverseLabel (T.dartLabel d) := by
  cases d <;> simp [DiagramDart.reverse]

variable {T}

namespace DiagramTriangle

theorem darts_length (f : T.DiagramTriangle) : f.darts.length = 3 := by
  cases he : f.expansion <;> simp [darts, he]

theorem source_ne_target (f : T.DiagramTriangle) {d : DiagramDart X}
    (hd : d ∈ f.darts) : d.source ≠ d.target := by
  have hl := (List.nodup_cons.mp f.distinct).1
  have hr := (List.nodup_cons.mp (List.nodup_cons.mp f.distinct).2).1
  have hleft : f.left.source ≠ f.left.target := fun h => hl (by simp [h])
  have hright : f.right.source ≠ f.right.target := by simpa [f.joins] using hr
  have hdiag : f.diagonal.source ≠ f.diagonal.target := by
    rw [← f.sameSource, ← f.sameTarget]
    exact fun h => hl (by simp [h])
  cases he : f.expansion <;>
    simp only [darts, he, Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
      List.mem_nil_iff, or_false] at hd
  all_goals
    rcases hd with rfl | rfl | rfl
    all_goals
      first
      | exact hleft
      | exact hleft.symm
      | exact hright
      | exact hright.symm
      | exact hdiag
      | exact hdiag.symm

/-- A triangle corner witnesses that both outward spoke labels are in a table
and its opposite edge is labelled by their difference in that table. -/
theorem corner [DecidableEq (DiagramDart X)] (f : T.DiagramTriangle)
    (hn : f.darts.Nodup) {d : DiagramDart X} (hd : d ∈ f.darts) :
    let next := f.darts.formPerm d
    let opposite := f.darts.formPerm next
    ∃ (i : ι) (a b : G i),
      T.entry i a = T.dartLabel d.reverse ∧ T.entry i b = T.dartLabel next ∧
        T.entry i (a⁻¹ * b) = T.dartLabel opposite.reverse := by
  obtain ⟨i, a, b, ha, hb, hab⟩ := f.valid
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  have step₁ := List.formPerm_apply_getElem f.darts hn k hk
  have hlen := f.darts_length
  have klt : k < 3 := by omega
  let j := (k + 1) % f.darts.length
  have hj : j < f.darts.length := by dsimp [j]; exact Nat.mod_lt _ (by omega)
  have step₂ := List.formPerm_apply_getElem f.darts hn j hj
  change f.darts.formPerm f.darts[j] = _ at step₂
  dsimp only
  rw [step₁, step₂]
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases_k with rfl | rfl | rfl <;> cases hf : f.expansion
  · exact ⟨i, a⁻¹, b, by simp [DiagramDart.reverse, darts, hf, ← ha],
      by simp [darts, hf, ← hb], by simp [DiagramDart.reverse, j, darts, hf, ← hab]⟩
  · exact ⟨i, (a * b)⁻¹, b⁻¹, by simp [DiagramDart.reverse, darts, hf, ← hab],
      by simp [darts, hf, ← hb], by simp [DiagramDart.reverse, j, darts, hf, ← ha, mul_assoc]⟩
  · exact ⟨i, b⁻¹, (a * b)⁻¹, by simp [DiagramDart.reverse, darts, hf, ← hb],
      by simp [darts, hf, ← hab],
      by simp [DiagramDart.reverse, j, darts, hf, ← ha, mul_inv_rev, ← mul_assoc]⟩
  · exact ⟨i, b, a⁻¹, by simp [DiagramDart.reverse, darts, hf, ← hb],
      by simp [darts, hf, ← ha], by simp [DiagramDart.reverse, j, darts, hf, ← hab, mul_inv_rev]⟩
  · exact ⟨i, a * b, a, by simp [DiagramDart.reverse, darts, hf, ← hab],
      by simp [darts, hf, ← ha],
      by simp [DiagramDart.reverse, j, darts, hf, ← hb, mul_inv_rev, mul_assoc]⟩
  · exact ⟨i, a, a * b, by simp [DiagramDart.reverse, darts, hf, ← ha],
      by simp [darts, hf, ← hab], by simp [DiagramDart.reverse, j, darts, hf, ← hb]⟩

end DiagramTriangle

namespace ShellingIncidence

variable {top : X} {path : List X}

@[simp] theorem edgeFlip_val (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.edgeFlip d).val = d.val.reverse := rfl

@[simp] theorem edgeFlip_source (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.edgeFlip d).val.source = d.val.target := by rw [edgeFlip_val]; cases d.val <;> rfl

@[simp] theorem edgeFlip_target (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.edgeFlip d).val.target = d.val.source := by rw [edgeFlip_val]; cases d.val <;> rfl

/-- The oriented side joining the targets of successive spokes in a rotation. -/
noncomputable def linkDart (D : T.ShellingIncidence top path) (d : D.Dart) : D.Dart :=
  D.edgeFlip (D.faceSuccessor (D.vertexRotation d))

theorem linkDart_target (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.linkDart d).val.target = (D.vertexRotation d).val.target := by
  rw [linkDart, edgeFlip_target, faceSuccessor_source]

variable {bottom : X}

private theorem outside_target_not_interior (D : T.ShellingIncidence top [bottom])
    {d : DiagramDart X} (hd : d ∈ D.outsideDarts) : d.target < 2 := by
  obtain ⟨e, he₀, he₁, -, he⟩ := D.lower.exists_singleton
  rw [outsideDarts, he] at hd
  have hh : d = .forward e ∨ d = .backward D.topEdge := by simpa using hd
  rcases hh with rfl | rfl
  · simp [DiagramDart.target, he₁]
  · simp [DiagramDart.target, D.topEndpts.1]

theorem dart_source_ne_target (D : T.ShellingIncidence top [bottom]) (d : D.Dart) :
    d.val.source ≠ d.val.target := by
  obtain ⟨l, hl, hld⟩ := List.mem_flatten.mp d.prop
  have hface : l ∈ D.faces.map DiagramTriangle.darts ∨ l = D.outsideDarts := by
    simpa [faceDarts] using hl
  rcases hface with hface | rfl
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hface
    exact f.source_ne_target hld
  · obtain ⟨e, he₀, he₁, -, he⟩ := D.lower.exists_singleton
    rw [outsideDarts, he] at hld
    have hh : d.val = .forward e ∨ d.val = .backward D.topEdge := by simpa using hld
    rcases hh with hh | hh
    · simp [hh, DiagramDart.source, DiagramDart.target, he₀, he₁]
    · simp [hh, DiagramDart.source, DiagramDart.target, D.topEndpts.1, D.topEndpts.2.1]

theorem triangle_at_interior_corner (D : T.ShellingIncidence top [bottom])
    (d : D.Dart) (hi : 2 ≤ d.val.source) :
    ∃ f ∈ D.faces, (D.edgeFlip d).val ∈ f.darts := by
  obtain ⟨l, hl, hld⟩ := List.mem_flatten.mp (D.edgeFlip d).prop
  have hface : l ∈ D.faces.map DiagramTriangle.darts ∨ l = D.outsideDarts := by
    simpa [faceDarts] using hl
  rcases hface with hface | rfl
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hface
    exact ⟨f, hf, hld⟩
  · have hlt := D.outside_target_not_interior hld
    rw [edgeFlip_target] at hlt
    omega

theorem own_faces_nodup (D : T.ShellingIncidence top path)
    {f : T.DiagramTriangle} (hf : f ∈ D.faces) :
    f.darts ∈ D.faceDarts ∧ f.darts.Nodup := by
  have hm : f.darts ∈ D.faceDarts := List.mem_append_left _ (List.mem_map_of_mem hf)
  exact ⟨hm, face_nodup_of_flatten_nodup D.face_darts_nodup hm⟩

theorem linkDart_source (D : T.ShellingIncidence top [bottom]) (d : D.Dart)
    (hi : 2 ≤ d.val.source) : (D.linkDart d).val.source = d.val.target := by
  classical
  obtain ⟨f, hf, hd⟩ := D.triangle_at_interior_corner d hi
  obtain ⟨hm, hn⟩ := D.own_faces_nodup hf
  let e := D.edgeFlip d
  have next (z : D.Dart) (hz : z.val ∈ f.darts) :
      (D.faceSuccessor z).val ∈ f.darts := by
    rw [D.faceSuccessor_agrees hm z hz]
    exact List.formPerm_apply_mem_of_mem hz
  have k₁ := D.faceSuccessor_agrees hm e hd
  have h₁ := next e hd
  have k₂ := D.faceSuccessor_agrees hm (D.faceSuccessor e) h₁
  have h₂ := next _ h₁
  have k₃ := D.faceSuccessor_agrees hm (D.faceSuccessor (D.faceSuccessor e)) h₂
  have hpow := List.formPerm_pow_length_eq_one_of_nodup f.darts hn
  rw [f.darts_length] at hpow
  have hcyc : (D.faceSuccessor (D.faceSuccessor (D.faceSuccessor e))).val = e.val := by
    rw [k₃, k₂, k₁]
    change (f.darts.formPerm ^ 3) e.val = e.val
    rw [hpow]
    rfl
  change (D.edgeFlip (D.faceSuccessor (D.faceSuccessor e))).val.source = _
  rw [edgeFlip_source, ← D.faceSuccessor_source, hcyc]
  exact D.edgeFlip_source d

/-- The face at an interior vertex supplies the exact table label of the edge
across a corner of the vertex link. -/
theorem linkDart_label (D : T.ShellingIncidence top [bottom]) (d : D.Dart)
    (hi : 2 ≤ d.val.source) :
    ∃ h : T.SharesTable (T.dartLabel d.val) (T.dartLabel (D.vertexRotation d).val),
      T.dartLabel (D.linkDart d).val = T.difference h := by
  classical
  obtain ⟨f, hf, hd⟩ := D.triangle_at_interior_corner d hi
  obtain ⟨hm, hn⟩ := D.own_faces_nodup hf
  have hnext : (D.vertexRotation d).val = f.darts.formPerm (D.edgeFlip d).val :=
    D.faceSuccessor_agrees hm (D.edgeFlip d) hd
  have hrot := D.faceSuccessor_agrees hm (D.vertexRotation d)
    (hnext ▸ List.formPerm_apply_mem_of_mem hd)
  obtain ⟨i, a, b, ha, hb, hab⟩ := f.corner hn hd
  rw [edgeFlip_val, DiagramDart.reverse_involutive] at ha
  rw [← hnext] at hb hab
  rw [← hrot] at hab
  let shares : T.SharesTable (T.dartLabel d.val) (T.dartLabel (D.vertexRotation d).val) :=
    ⟨i, a, b, ha, hb⟩
  exact ⟨shares, hab.symm.trans (T.difference_entry shares i a b ha hb).symm⟩

theorem vertexRotation_ne_at_interior (D : T.ShellingIncidence top [bottom])
    (d : D.Dart) (hd : 2 ≤ d.val.source) : D.vertexRotation d ≠ d := by
  intro he
  apply D.dart_source_ne_target (D.linkDart d)
  rw [D.linkDart_source d hd, D.linkDart_target d, he]

/-- The oriented edges with this source, counting parallel edges separately. -/
def outgoingDartValues (D : T.ShellingIncidence top path) (v : Nat) : List (DiagramDart X) :=
  D.faceDarts.flatten.filter (fun d => d.source == v)

theorem mem_outgoingDartValues (D : T.ShellingIncidence top path) {v : Nat} {d : DiagramDart X} :
    d ∈ D.outgoingDartValues v ↔ d ∈ D.faceDarts.flatten ∧ d.source = v := by
  exact List.mem_filter.trans (and_congr_right (fun _ => beq_iff_eq))

theorem outgoingDartValues_nodup (D : T.ShellingIncidence top path) (v : Nat) :
    (D.outgoingDartValues v).Nodup := D.face_darts_nodup.filter _

@[simp] theorem outgoingDartValues_length (D : T.ShellingIncidence top path) (v : Nat) :
    (D.outgoingDartValues v).length = D.degree v := by
  have hcount (l : List (DiagramEdge X)) :
      (l.map DiagramEdge.source).count v + (l.map DiagramEdge.target).count v =
        (l.flatMap (fun e => [e.source, e.target])).count v := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.map_cons, List.count_cons, List.flatMap_cons, List.count_append,
        List.count_nil]
      omega
  unfold outgoingDartValues degree endpointOccurrences
  rw [← List.countP_eq_length_filter, D.face_darts_perm.countP_eq, List.countP_append,
    List.countP_map, List.countP_map]
  have h := hcount D.edges
  simp only [List.count_eq_countP, List.countP_map] at h
  exact h

/-- Every vertex named by the incidence diagram has an outgoing dart. -/
theorem exists_outgoingDart (D : T.ShellingIncidence top path) {v : Nat}
    (hv : v < D.vertexCount) : ∃ d : D.Dart, d.val.source = v := by
  obtain ⟨e, he, hs | ht⟩ := D.verticesCovered v hv
  · refine ⟨⟨.forward e, D.face_darts_perm.mem_iff.mpr ?_⟩, hs.symm⟩
    exact List.mem_append_left _ (List.mem_map_of_mem he)
  · refine ⟨⟨.backward e, D.face_darts_perm.mem_iff.mpr ?_⟩, ht.symm⟩
    exact List.mem_append_right _ (List.mem_map_of_mem he)

theorem vertexRotation_cycle_source (D : T.ShellingIncidence top path) {d e : D.Dart}
    (h : D.vertexRotation.SameCycle d e) : e.val.source = d.val.source := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, vertexRotation_preserves_source, ih]

/-- Enumerate one rotation orbit as a cyclic list of outward spokes. -/
noncomputable def linkSpokes (D : T.ShellingIncidence top path) (d : D.Dart) : List D.Dart := by
  classical
  exact D.vertexRotation.toList d

noncomputable def linkSuccessor (D : T.ShellingIncidence top path) {d e : D.Dart}
    (he : e ∈ D.linkSpokes d) : D.Dart := by
  classical
  exact (D.linkSpokes d).next e he

theorem linkSpokes_nodup (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.linkSpokes d).Nodup := by
  classical
  exact Equiv.Perm.nodup_toList _ _

theorem linkSpokes_next (D : T.ShellingIncidence top path) {d e : D.Dart}
    (he : e ∈ D.linkSpokes d) :
    D.linkSuccessor he = D.vertexRotation e := by
  classical
  exact Equiv.Perm.next_toList_eq_apply _ _ _ he

theorem linkSpokes_source (D : T.ShellingIncidence top path) {d e : D.Dart}
    (he : e ∈ D.linkSpokes d) : e.val.source = d.val.source := by
  classical
  exact D.vertexRotation_cycle_source (Equiv.Perm.mem_toList_iff.mp he).1

theorem linkSpokes_length_le_degree (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.linkSpokes d).length ≤ D.degree d.val.source := by
  classical
  rw [← D.outgoingDartValues_length]
  rw [← List.length_map (f := Subtype.val) (as := D.linkSpokes d)]
  apply ((D.linkSpokes_nodup d).map Subtype.val_injective).length_le_of_subset
  intro z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  exact D.mem_outgoingDartValues.mpr ⟨e.prop, D.linkSpokes_source he⟩

theorem two_le_linkSpokes_length (D : T.ShellingIncidence top [bottom]) (d : D.Dart)
    (hi : 2 ≤ d.val.source) : 2 ≤ (D.linkSpokes d).length := by
  classical
  exact Equiv.Perm.two_le_length_toList_iff_mem_support.mpr
    (Equiv.Perm.mem_support.mpr (D.vertexRotation_ne_at_interior d hi))

/-- At any collision there is an interior rotation link with two to five
spokes, and every consecutive pair has a labelled opposite side. -/
theorem short_link_of_generator_eq {top bottom : X} (hne : top ≠ bottom)
    (heq : T.generator top = T.generator bottom) :
    ∃ (D : T.ShellingIncidence top [bottom]) (e : DiagramEdge X) (d : D.Dart),
      D.lower.edges = [e] ∧ D.topEdge.id ≠ e.id ∧ 2 ≤ d.val.source ∧
      2 ≤ (D.linkSpokes d).length ∧ (D.linkSpokes d).length ≤ 5 ∧
      ∀ a ∈ D.linkSpokes d,
        ∃ h : T.SharesTable (T.dartLabel a.val) (T.dartLabel (D.vertexRotation a).val),
          (D.linkDart a).val.source = a.val.target ∧
          (D.linkDart a).val.target = (D.vertexRotation a).val.target ∧
          T.dartLabel (D.linkDart a).val = T.difference h := by
  obtain ⟨D, e, v, hlow, hneq, hi, hv, -, hv₅⟩ :=
    low_degree_bigon_of_generator_eq hne heq
  obtain ⟨d, hvd⟩ := D.exists_outgoingDart hv
  have hid : 2 ≤ d.val.source := hvd ▸ hi
  have hdeg : D.degree d.val.source ≤ 5 := hvd ▸ hv₅
  refine ⟨D, e, d, hlow, hneq, hid, D.two_le_linkSpokes_length d hid,
    (D.linkSpokes_length_le_degree d).trans hdeg, ?_⟩
  intro a ha
  have hai : 2 ≤ a.val.source := (D.linkSpokes_source ha) ▸ hid
  obtain ⟨h, hlabel⟩ := D.linkDart_label a hai
  exact ⟨h, D.linkDart_source a hai, D.linkDart_target a, hlabel⟩

end ShellingIncidence

end MultiplicationTables
end RamseyGroups
