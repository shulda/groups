module

public import Groups.Development.Links

@[expose] public section

namespace RamseyGroups

universe u v w

namespace MultiplicationTables

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}

theorem inverseLabel_difference {a b : X} (h : T.SharesTable a b)
    (h' : T.SharesTable b a) : T.inverseLabel (T.difference h) = T.difference h' := by
  have hw := h
  obtain ⟨i, x, y, hx, hy⟩ := hw
  rw [T.difference_entry h i x y hx hy, T.difference_entry h' i y x hy hx,
    inverseLabel_entry, mul_inv_rev, inv_inv]

/-- If both numbered edges have the same endpoints in their original
orientation, equality of labels in any common direction gives the same
edge label in the original orientation. -/
theorem edge_label_eq_of_aligned_darts {a b : DiagramDart X}
    (hsrc : a.edge.source = b.edge.source) (htgt : a.edge.target = b.edge.target)
    (hpos : a.source = b.source) (hne : a.source ≠ a.target)
    (hlabel : T.dartLabel a = T.dartLabel b) : a.edge.label = b.edge.label := by
  cases a <;> cases b <;>
    simp only [DiagramDart.edge, DiagramDart.source, DiagramDart.target,
      dartLabel_forward, dartLabel_backward] at *
  · exact hlabel
  · exact (hne (hpos.trans htgt.symm)).elim
  · exact (hne (hpos.trans hsrc.symm)).elim
  · simpa only [inverseLabel_inverseLabel] using congrArg T.inverseLabel hlabel

namespace DiagramTriangle

theorem edge_mem_iff_exists_dart (f : T.DiagramTriangle) (e : DiagramEdge X) :
    e ∈ f.edges ↔ ∃ d ∈ f.darts, d.edge = e := by
  cases h : f.expansion <;>
    simp [edges, darts, h, DiagramDart.edge, eq_comm, or_comm, or_left_comm, or_assoc]

theorem edge_mem_iff_mem_darts_map (f : T.DiagramTriangle) (e : DiagramEdge X) :
    e ∈ f.edges ↔ e ∈ f.darts.map DiagramDart.edge :=
  (f.edge_mem_iff_exists_dart e).trans List.mem_map.symm

theorem edges_nodup (f : T.DiagramTriangle) : f.edges.Nodup := by
  have h₁ : f.left.source ≠ f.left.target := by
    intro h
    exact (List.nodup_cons.mp f.distinct).1 (by simp [h])
  have h₂ : f.left.source ≠ f.right.target := by
    intro h
    exact (List.nodup_cons.mp f.distinct).1 (by simp [h])
  have h₃ : f.left.target ≠ f.right.target := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp f.distinct).2).1 (by simp [h])
  have hlr : f.left ≠ f.right :=
    fun h => h₁ ((congrArg DiagramEdge.source h).trans f.joins.symm)
  have hld : f.left ≠ f.diagonal :=
    fun h => h₃ ((congrArg DiagramEdge.target h).trans f.sameTarget.symm)
  have hrd : f.right ≠ f.diagonal :=
    fun h => h₁ (f.sameSource.trans ((congrArg DiagramEdge.source h).symm.trans f.joins.symm))
  simp [edges, hlr, hld, hrd]

theorem darts_edges_nodup (f : T.DiagramTriangle) :
    (f.darts.map DiagramDart.edge).Nodup := by
  have h := f.edges_nodup
  cases he : f.expansion <;> simp only [darts, he, Bool.false_eq_true, ite_false, ite_true,
    List.map_cons, List.map_nil, DiagramDart.edge] <;> grind [edges, List.nodup_cons]

end DiagramTriangle

namespace ShellingIncidence

variable {top bottom : X}

theorem vertexRotation_twice_of_two (D : T.ShellingIncidence top [bottom])
    (d : D.Dart) (hi : 2 ≤ d.val.source) (h₂ : (D.linkSpokes d).length = 2) :
    D.vertexRotation (D.vertexRotation d) = d := by
  classical
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp h₂
  have hn := D.vertexRotation_ne_at_interior d hi
  have hs : d ∈ D.vertexRotation.support := Equiv.Perm.mem_support.mpr hn
  have pow_mem (n : ℕ) : (D.vertexRotation ^ n) d ∈ D.linkSpokes d :=
    Equiv.Perm.pow_apply_mem_toList_iff_mem_support.mpr hs
  have h₀ : d = a ∨ d = b := by simpa [hab] using pow_mem 0
  have h₁ : D.vertexRotation d = a ∨ D.vertexRotation d = b := by
    simpa [hab] using pow_mem 1
  have h₂' : D.vertexRotation (D.vertexRotation d) = a ∨
      D.vertexRotation (D.vertexRotation d) = b := by
    simpa [hab, pow_two, Equiv.Perm.mul_apply] using pow_mem 2
  have hn' : D.vertexRotation (D.vertexRotation d) ≠ D.vertexRotation d :=
    fun h => hn (D.vertexRotation.injective h)
  grind

/-- The interior face traversed at a spoke is exactly its reverse, the next
spoke, and the reverse of the link side. -/
theorem exists_face_at_spoke (D : T.ShellingIncidence top [bottom])
    (d : D.Dart) (hi : 2 ≤ d.val.source) :
    ∃ f ∈ D.faces, [(D.edgeFlip d).val, (D.vertexRotation d).val,
      (D.edgeFlip (D.linkDart d)).val].Perm f.darts := by
  classical
  obtain ⟨f, hf, hd⟩ := D.triangle_at_interior_corner d hi
  obtain ⟨hm, _⟩ := D.own_faces_nodup hf
  have next (z : D.Dart) (hz : z.val ∈ f.darts) :
      (D.faceSuccessor z).val ∈ f.darts := by
    rw [D.faceSuccessor_agrees hm z hz]
    exact List.formPerm_apply_mem_of_mem hz
  have hrot : (D.vertexRotation d).val ∈ f.darts := next _ hd
  have hside : (D.edgeFlip (D.linkDart d)).val ∈ f.darts := by
    have h := next _ hrot
    change (↑(D.faceSuccessor (D.vertexRotation d)) : DiagramDart X).reverse.reverse ∈ f.darts
    rwa [DiagramDart.reverse_involutive]
  have n₁ : (D.edgeFlip d).val ≠ (D.vertexRotation d).val := by
    intro he
    have hs := congrArg DiagramDart.source he
    rw [edgeFlip_source, D.vertexRotation_preserves_source] at hs
    exact D.dart_source_ne_target d hs.symm
  have n₂ : (D.edgeFlip d).val ≠ (D.edgeFlip (D.linkDart d)).val := by
    intro he
    have ht := congrArg DiagramDart.target he
    rw [edgeFlip_target, edgeFlip_target, D.linkDart_source d hi] at ht
    exact D.dart_source_ne_target d ht
  have n₃ : (D.vertexRotation d).val ≠ (D.edgeFlip (D.linkDart d)).val := by
    intro he
    have hs := congrArg DiagramDart.source he
    rw [edgeFlip_source, D.linkDart_target] at hs
    exact D.dart_source_ne_target (D.vertexRotation d) hs
  have hnodup : [(D.edgeFlip d).val, (D.vertexRotation d).val,
      (D.edgeFlip (D.linkDart d)).val].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil]
    exact ⟨fun h => h.elim n₁ n₂, n₃, by simp⟩
  refine ⟨f, hf, (hnodup.subperm ?_).perm_of_length_le (by simp [f.darts_length])⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact hd
  · exact hrot
  · exact hside

/-- In a two-spoke link the two opposite sides, read in the same direction,
are parallel, distinct, and carry the same table label. -/
theorem degreeTwoLink_parallel (D : T.ShellingIncidence top [bottom])
    (d : D.Dart) (hi : 2 ≤ d.val.source) (h₂ : (D.linkSpokes d).length = 2) :
    let a := (D.linkDart d).val
    let b := (D.edgeFlip (D.linkDart (D.vertexRotation d))).val
    a.edge ≠ b.edge ∧ a.source = b.source ∧ a.target = b.target ∧
      T.dartLabel a = T.dartLabel b := by
  let r := D.vertexRotation d
  have hrr : D.vertexRotation r = d := D.vertexRotation_twice_of_two d hi h₂
  have hir : 2 ≤ r.val.source := (D.vertexRotation_preserves_source d).symm ▸ hi
  obtain ⟨f, hf, hfd⟩ := D.exists_face_at_spoke d hi
  obtain ⟨g, hg, hgd⟩ := D.exists_face_at_spoke r hir
  have hdiff : (D.linkDart d).val.edge ≠ (D.edgeFlip (D.linkDart r)).val.edge := by
    intro he
    have hfg : f = g := by
      apply D.faceEdges_injective hf hg
      intro e
      rw [f.edge_mem_iff_mem_darts_map, g.edge_mem_iff_mem_darts_map,
        ← (hfd.map DiagramDart.edge).mem_iff, ← (hgd.map DiagramDart.edge).mem_iff]
      have he' : (D.linkDart d).val.edge = (D.linkDart r).val.edge := by
        simpa only [edgeFlip_val, DiagramDart.edge_reverse] using he
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        hrr, edgeFlip_val, DiagramDart.edge_reverse, he']
      change (e = d.val.edge ∨ e = r.val.edge ∨ e = (D.linkDart r).val.edge) ↔ _
      exact or_left_comm
    have hd : d.val ∈ f.darts := hfg ▸
      hgd.mem_iff.mp (by simp [hrr])
    have hflip : (D.edgeFlip d).val ∈ f.darts := hfd.mem_iff.mp (by simp)
    have hn := (D.own_faces_nodup hf).2
    have hinj := (List.nodup_map_iff_inj_on hn).mp f.darts_edges_nodup
    have heq := hinj _ hflip _ hd (by simp)
    exact DiagramDart.reverse_ne _ heq
  refine ⟨hdiff, ?_, ?_, ?_⟩
  · rw [D.linkDart_source d hi, edgeFlip_source, D.linkDart_target, hrr]
  · rw [D.linkDart_target, edgeFlip_target, D.linkDart_source r hir]
  · obtain ⟨ad, had⟩ := D.linkDart_label d hi
    obtain ⟨bd, hbd⟩ : ∃ bd : T.SharesTable (T.dartLabel r.val) (T.dartLabel d.val),
        T.dartLabel (D.linkDart r).val = T.difference bd := by
      simpa only [hrr] using D.linkDart_label r hir
    rw [had, edgeFlip_val, dartLabel_reverse, hbd, inverseLabel_difference bd ad]

/-- A two-spoke link in a bigon with unequal boundary labels forces a
parallel pair other than the two boundary edges. -/
theorem degreeTwoLink_internal_parallel (D : T.ShellingIncidence top [bottom])
    (d : D.Dart) (hi : 2 ≤ d.val.source) (h₂ : (D.linkSpokes d).length = 2)
    (hne : top ≠ bottom) :
    ∃ a b : D.Dart, a.val.edge ≠ b.val.edge ∧ a.val.source = b.val.source ∧
      a.val.target = b.val.target ∧ T.dartLabel a.val = T.dartLabel b.val ∧
      ¬ ((a.val.edge = D.topEdge ∧ b.val.edge ∈ D.lower.edges) ∨
        (b.val.edge = D.topEdge ∧ a.val.edge ∈ D.lower.edges)) := by
  let a := D.linkDart d
  let b := D.edgeFlip (D.linkDart (D.vertexRotation d))
  obtain ⟨hedge, hsource, htarget, hlabel⟩ := D.degreeTwoLink_parallel d hi h₂
  refine ⟨a, b, hedge, hsource, htarget, hlabel, ?_⟩
  obtain ⟨e, he₀, he₁, hel, helow⟩ := D.lower.exists_singleton
  rw [helow]
  simp only [List.mem_singleton]
  have contradict {x y : D.Dart} (hx : x.val.edge = D.topEdge) (hy : y.val.edge = e)
      (hsource : x.val.source = y.val.source) (hlabel : T.dartLabel x.val = T.dartLabel y.val) :
      False := by
    have hs : x.val.edge.source = y.val.edge.source := by rw [hx, hy, D.topEndpts.1, he₀]
    have ht : x.val.edge.target = y.val.edge.target := by rw [hx, hy, D.topEndpts.2.1, he₁]
    have heq := edge_label_eq_of_aligned_darts hs ht hsource (D.dart_source_ne_target x) hlabel
    exact hne (D.topEndpts.2.2.symm.trans ((congrArg DiagramEdge.label hx).symm.trans
      (heq.trans ((congrArg DiagramEdge.label hy).trans hel))))
  rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
  · exact contradict ha hb hsource hlabel
  · exact contradict hb ha hsource.symm hlabel.symm

end ShellingIncidence

end MultiplicationTables
end RamseyGroups
