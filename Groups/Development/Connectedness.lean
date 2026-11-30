module

public import Groups.Development.Links
public import Groups.Development.OrbitCounts

@[expose] public section

namespace RamseyGroups

universe u v w

namespace MultiplicationTables.ShellingIncidence

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X} {top : X} {path : List X}

/-- A step along a face or across an edge in the capped diagram. -/
def DartStep (D : T.ShellingIncidence top path) (d e : D.Dart) : Prop :=
  D.faceSuccessor d = e ∨ D.edgeFlip d = e

theorem reach_of_face_cycle (D : T.ShellingIncidence top path) {d e : D.Dart}
    (h : D.faceSuccessor.SameCycle d e) : Relation.EqvGen D.DartStep d e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rfl))

theorem dart_edge_mem (D : T.ShellingIncidence top path) (d : D.Dart) :
    d.val.edge ∈ D.edges := by
  obtain ⟨d, hd⟩ := d
  have hm := D.face_darts_perm.mem_iff.mp hd
  cases d <;> simpa [DiagramDart.edge] using hm

def topDart (D : T.ShellingIncidence top path) : D.Dart :=
  ⟨.backward D.topEdge,
    D.face_darts_perm.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem D.top_mem))⟩

private theorem old_edge_of_backward (D : T.ShellingIncidence top path) (e : DiagramEdge X)
    (he : e ∈ D.edges) (hn : e ≠ D.topEdge) :
    ∃ (old : D.Dart) (f : T.DiagramTriangle),
      f ∈ D.faces ∧ old.val ∈ f.darts ∧ .backward e ∈ f.darts ∧ old.val.edge.id < e.id := by
  have hm := D.backwardIncidence.mem_iff.mpr he
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp hm
    have hfne : f.forward ≠ [] := by
      cases h : f.expansion <;> simp [DiagramTriangle.forward, h]
    obtain ⟨old, ho⟩ := List.exists_mem_of_ne_nil f.forward hfne
    have hd_old : DiagramDart.forward old ∈ f.darts :=
      f.darts_perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem ho))
    have hd_new : DiagramDart.backward e ∈ f.darts :=
      f.darts_perm.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem he'))
    have hf' : f.darts ∈ D.faceDarts :=
      List.mem_append_left _ (List.mem_map_of_mem hf)
    exact ⟨⟨.forward old, List.mem_flatten_of_mem hf' hd_old⟩,
      f, hf, hd_old, hd_new, D.edgeBirthOrder f hf old ho e he'⟩
  · exact (hn (List.mem_singleton.mp hm)).elim

/-- Each new edge connects across its creating face to an earlier edge,
so every dart is connected to the initial edge. -/
theorem reaches_topDart (D : T.ShellingIncidence top path) (d : D.Dart) :
    Relation.EqvGen D.DartStep d D.topDart := by
  have aux (n : Nat) : ∀ a : D.Dart, a.val.edge.id = n →
      Relation.EqvGen D.DartStep a D.topDart := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn
      let e := a.val.edge
      have he := D.dart_edge_mem a
      let b : D.Dart := ⟨.backward e, D.face_darts_perm.mem_iff.mpr
        (List.mem_append_right _ (List.mem_map_of_mem he))⟩
      have reach : Relation.EqvGen D.DartStep a b := by
        obtain ⟨d, hd⟩ := a
        cases d
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.refl _
      apply Relation.EqvGen.trans _ _ _ reach
      by_cases h : e = D.topEdge
      · have hb : b = D.topDart := Subtype.ext (congrArg DiagramDart.backward h)
        exact hb ▸ Relation.EqvGen.refl _
      · obtain ⟨older, f, hf, ho, hb, hlt⟩ := D.old_edge_of_backward e he h
        have hcycle : D.faceSuccessor.SameCycle b older :=
          (D.faceSuccessor_sameCycle_iff b older).mpr
            ⟨f.darts, List.mem_append_left _ (List.mem_map_of_mem hf), hb, ho⟩
        exact Relation.EqvGen.trans _ _ _ (D.reach_of_face_cycle hcycle)
          (ih _ (hn ▸ hlt) older rfl)
  exact aux _ d rfl

theorem darts_connected (D : T.ShellingIncidence top path) (d e : D.Dart) :
    Relation.EqvGen D.DartStep d e :=
  Relation.EqvGen.trans _ _ _ (D.reaches_topDart d)
    (Relation.EqvGen.symm _ _ (D.reaches_topDart e))

theorem dart_source_lt (D : T.ShellingIncidence top path) (d : D.Dart) :
    d.val.source < D.vertexCount := by
  have h := D.endpointsBound _ (D.dart_edge_mem d)
  obtain ⟨d, _⟩ := d
  cases d
  · exact h.1
  · exact h.2

/-- Every rotation orbit has a well-defined numbered source. -/
noncomputable def rotationSource (D : T.ShellingIncidence top path) :
    Quotient (Equiv.Perm.SameCycle.setoid D.vertexRotation) → Fin D.vertexCount :=
  Quotient.lift (fun d => ⟨d.val.source, D.dart_source_lt d⟩)
    (fun _ _ h => Fin.ext (D.vertexRotation_cycle_source h).symm)

theorem rotationSource_onto (D : T.ShellingIncidence top path) :
    Function.Surjective D.rotationSource := by
  intro v
  obtain ⟨d, hd⟩ := D.exists_outgoingDart v.isLt
  exact ⟨Quotient.mk _ d, Fin.ext hd⟩

/-- Equality in the Euler inequality rules out splitting a numbered vertex
into more than one rotation orbit. The two remaining cycle counts correspond
to the oriented faces and the undirected edges. -/
theorem rotation_cycle_eq_source_of_counts (D : T.ShellingIncidence top path)
    (hEuler : D.vertexCount + D.faces.length = D.edges.length + 1)
    (hFaces : letI := Classical.decEq D.Dart
      PermutationEuler.cycleCount D.faceSuccessor = D.faces.length + 1)
    (hEdges : letI := Classical.decEq D.Dart
      PermutationEuler.cycleCount D.edgeFlip = D.edges.length)
    (d e : D.Dart) : D.vertexRotation.SameCycle d e ↔ d.val.source = e.val.source := by
  let := Classical.decEq D.Dart
  have he := PermutationEuler.cycleCount_euler D.faceSuccessor D.edgeFlip D.darts_connected
  change PermutationEuler.cycleCount D.faceSuccessor +
    PermutationEuler.cycleCount D.edgeFlip + PermutationEuler.cycleCount D.vertexRotation ≤ _ at he
  rw [hFaces, hEdges, D.card_dart, PermutationEuler.cycleCount_eq_card_orbits] at he
  have hlo := Nat.card_le_card_of_surjective D.rotationSource D.rotationSource_onto
  rw [Nat.card_fin] at hlo
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid D.vertexRotation)) =
      Nat.card (Fin D.vertexCount) := by rw [Nat.card_fin]; omega
  have hi := ((Nat.bijective_iff_surjective_and_card D.rotationSource).mpr
    ⟨D.rotationSource_onto, hcard⟩).1
  constructor
  · exact fun h => (D.vertexRotation_cycle_source h).symm
  · intro hx
    exact Quotient.exact (hi (Fin.ext hx))

/-- In a realized spherical shelling, the geometric vertices are exactly the
orbits of vertex rotation. -/
theorem rotation_cycle_eq_source (D : T.ShellingIncidence top path)
    (hEuler : D.vertexCount + D.faces.length = D.edges.length + 1)
    (d e : D.Dart) : D.vertexRotation.SameCycle d e ↔ d.val.source = e.val.source := by
  let := Classical.decEq D.Dart
  exact D.rotation_cycle_eq_source_of_counts hEuler D.cycleCount_faceSuccessor
    D.cycleCount_edgeFlip d e

/-- Once there is a single orbit at a numbered vertex, the concrete link
traverses every outward spoke of that vertex. -/
theorem linkSpokes_perm_outgoing_of_vertex_orbits {bottom : X}
    (D : T.ShellingIncidence top [bottom]) (d : D.Dart)
    (hi : 2 ≤ d.val.source)
    (hv : ∀ a : D.Dart, D.vertexRotation.SameCycle d a ↔ d.val.source = a.val.source) :
    ((D.linkSpokes d).map Subtype.val).Perm (D.outgoingDartValues d.val.source) := by
  classical
  apply (List.perm_ext_iff_of_nodup
    ((D.linkSpokes_nodup d).map Subtype.val_injective) (D.outgoingDartValues_nodup _)).mpr
  intro a
  constructor
  · intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact D.mem_outgoingDartValues.mpr ⟨e.prop, D.linkSpokes_source he⟩
  · intro hm
    obtain ⟨ha, he⟩ := D.mem_outgoingDartValues.mp hm
    let e : D.Dart := ⟨a, ha⟩
    have hcycle : D.vertexRotation.SameCycle d e := (hv e).mpr he.symm
    exact List.mem_map.mpr ⟨e, Equiv.Perm.mem_toList_iff.mpr ⟨hcycle,
      Equiv.Perm.mem_support.mpr (D.vertexRotation_ne_at_interior d hi)⟩, rfl⟩

theorem linkSpokes_length_eq_degree_of_vertex_orbits {bottom : X}
    (D : T.ShellingIncidence top [bottom]) (d : D.Dart) (hi : 2 ≤ d.val.source)
    (hv : ∀ a : D.Dart, D.vertexRotation.SameCycle d a ↔ d.val.source = a.val.source) :
    (D.linkSpokes d).length = D.degree d.val.source := by
  have h := (D.linkSpokes_perm_outgoing_of_vertex_orbits d hi hv).length_eq
  rwa [List.length_map, D.outgoingDartValues_length] at h

theorem linkSpokes_length_eq_degree {bottom : X}
    (D : T.ShellingIncidence top [bottom]) (d : D.Dart) (hi : 2 ≤ d.val.source)
    (hEuler : D.vertexCount + D.faces.length = D.edges.length + 1) :
    (D.linkSpokes d).length = D.degree d.val.source :=
  D.linkSpokes_length_eq_degree_of_vertex_orbits d hi (D.rotation_cycle_eq_source hEuler d)

/-- An equality of distinct labels gives a bigon and a complete rotation
link at an interior vertex of degree two to five. -/
theorem full_short_link_of_generator_eq {top bottom : X} (hne : top ≠ bottom)
    (h : T.generator top = T.generator bottom) :
    ∃ (D : T.ShellingIncidence top [bottom]) (e : DiagramEdge X) (d : D.Dart),
      D.lower.edges = [e] ∧ D.topEdge.id ≠ e.id ∧
      D.vertexCount + D.faces.length = D.edges.length + 1 ∧ 2 ≤ d.val.source ∧
      2 ≤ (D.linkSpokes d).length ∧ (D.linkSpokes d).length ≤ 5 ∧
      ((D.linkSpokes d).map Subtype.val).Perm (D.outgoingDartValues d.val.source) := by
  obtain ⟨D, e, hl, hne', hEuler, hside⟩ := bigon_of_generator_eq hne h
  obtain ⟨v, hv, hvb, hv₂, hv₅⟩ := D.low_degree_of_bigon_counts e hl hne' hEuler hside
  obtain ⟨d, hd⟩ := D.exists_outgoingDart hvb
  have hi : 2 ≤ d.val.source := hd ▸ hv
  have hlen := D.linkSpokes_length_eq_degree d hi hEuler
  rw [hd] at hlen
  exact ⟨D, e, d, hl, hne', hEuler, hi, hlen ▸ hv₂, hlen ▸ hv₅,
    D.linkSpokes_perm_outgoing_of_vertex_orbits d hi (D.rotation_cycle_eq_source hEuler d)⟩

end MultiplicationTables.ShellingIncidence
end RamseyGroups
