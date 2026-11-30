module

public import Groups.Transfer.StarVisitPorts

@[expose] public section

namespace RamseyGroups.SubgroupProfile.StarData

open Transfer StarAmalgam

universe u v w

variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable {p : J → SubgroupProfile G D} {edge : J}
variable (s : StarData (ι := ι) (C := C) p edge)

/-- In the centre the increment comes from its common homomorphism. In a
leaf the increment has a profile in the original group. -/
def HasVisitValue (v : s.FullVisit) (y : D) : Prop :=
  match v.vertex with
  | .inl _ => ∃ c : C, s.fullCenter c = v.increment ∧ s.centerValue c = y
  | .inr ⟨i, _⟩ => ∃ x : Syllable p, s.fullLeaf i (x.2 : G) = v.increment ∧
      (p x.1).value x.2 = y

/-- A correction at a centre comes from the centre group, including the
identity correction at a junction. -/
theorem exists_center_endpoint_value (g : s.FullStar) (e : Option (Sym2 s.FullVertex))
    (rep : ∀ x ∈ e, RepresentsEdge x g) :
    ∃ c : C, s.fullCenter c = (s.portRep (s.endpointPort g e rep))⁻¹ * g ∧
      s.centerValue c = (p edge).value (s.endpointAdjustment g e rep) := by
  have h := s.endpointAdjustment_spec g e rep
  cases e with
  | none =>
      obtain ⟨ha, hp⟩ := h.1 rfl
      exact ⟨1, by rw [hp, map_one, inv_mul_cancel], by rw [ha, map_one, map_one]⟩
  | some x =>
      obtain ⟨i, _, hc, _⟩ := h.2 x (by simp)
      exact ⟨s.attach i (s.endpointAdjustment g (some x) rep), hc, s.centerValue_attach _ _⟩

/-- At a leaf the port is an actual edge. Its correction lies in the copy
of the distinguished subgroup in that leaf. -/
theorem leaf_endpoint_adjustment (i : ι) (base g : s.FullStar)
    (e : Option (Sym2 s.FullVertex)) (rep : ∀ x ∈ e, RepresentsEdge x g)
    (hport : s.endpointPort g e rep ∈ s.portBag (s.fullLeafCoset i base)) :
    s.fullLeaf i (s.endpointAdjustment g e rep : G) =
      (s.portRep (s.endpointPort g e rep))⁻¹ * g := by
  cases e with
  | none =>
      have hbad : s.fullLeafCoset i base = s.fullCentralCoset g := by
        exact hport
      cases hbad
  | some x =>
      obtain ⟨j, htag, _, hl⟩ := (s.endpointAdjustment_spec g (some x) rep).2 x (by simp)
      have hmem : s.fullLeafCoset i base ∈ x := hport
      rw [htag, Sym2.mem_iff] at hmem
      rcases hmem with heq | heq
      · cases heq
      · have hij : i = j := congrArg Sigma.fst (Sum.inr.inj heq)
        subst j
        exact hl

/-- The centre homomorphism applied to the difference from a common
representative gives a potential on the ports of that centre. -/
noncomputable def centerPortValue (base : s.FullStar) (a : s.Port) : D := by
  classical
  exact if h : s.fullCentralCoset base = s.fullCentralCoset (s.portRep a) then
    s.centerValue (s.centralDifference base (s.portRep a) h)
  else 1

theorem centerPortValue_eq (base : s.FullStar) (a : s.Port)
    (h : a ∈ s.portBag (s.fullCentralCoset base)) :
    let he : s.fullCentralCoset base = s.fullCentralCoset (s.portRep a) :=
      congrArg Sum.inl (s.portRep_represents h)
    s.centerPortValue base a = s.centerValue (s.centralDifference base (s.portRep a) he) := by
  have he : s.fullCentralCoset base = s.fullCentralCoset (s.portRep a) :=
    congrArg Sum.inl (s.portRep_represents h)
  exact dite_eq_left he

/-- In a leaf the port representatives determine differences inside the
ambient copy of the old group. -/
noncomputable def leafPortValue (i : ι) (base : s.FullStar) (a : s.Port) : G := by
  classical
  exact if h : s.fullLeafCoset i base = s.fullLeafCoset i (s.portRep a) then
    s.leafDifference i base (s.portRep a) h
  else 1

theorem fullLeaf_leafPortValue (i : ι) (base : s.FullStar) (a : s.Port)
    (h : a ∈ s.portBag (s.fullLeafCoset i base)) :
    s.fullLeaf i (s.leafPortValue i base a) = base⁻¹ * s.portRep a := by
  have he : s.fullLeafCoset i base = s.fullLeafCoset i (s.portRep a) :=
    congrArg Sum.inr (congrArg (Sigma.mk i) (s.portRep_represents h))
  rw [leafPortValue, dite_eq_left he, s.leafDifference_apply]

theorem corrected_center_value (v : s.FullVisit) (y : D) (base : s.FullStar)
    (hv : v.vertex = s.fullCentralCoset base) (hvalue : s.HasVisitValue v y)
    (hentry : s.entryPort v ∈ s.portBag v.vertex) (hexit : s.exitPort v ∈ s.portBag v.vertex) :
    s.visitCorrection v y =
      (s.centerPortValue base (s.entryPort v))⁻¹ * s.centerPortValue base (s.exitPort v) := by
  have hye : ∃ c : C, s.fullCenter c = v.increment ∧ s.centerValue c = y := by
    simpa [HasVisitValue, hv, fullCentralCoset, centralCoset] using hvalue
  obtain ⟨c, hc, hy⟩ := hye
  obtain ⟨u, hu, huv⟩ := s.exists_center_endpoint_value v.enter v.incoming v.incoming_rep
  obtain ⟨w, hw, hwv⟩ := s.exists_center_endpoint_value v.leave v.outgoing v.outgoing_rep
  rw [s.centerPortValue_eq base _ (hv ▸ hentry), s.centerPortValue_eq base _ (hv ▸ hexit)]
  rw [← hy]
  unfold visitCorrection
  rw [← huv, ← hwv]
  exact s.centerTransition_of_representatives _ v.enter v.leave _ base u c w hu hc hw _ _

noncomputable def leafVisitTransition (v : s.FullVisit) (x : Syllable p) :
    LeafTransition p edge :=
  ⟨s.endpointAdjustment v.enter v.incoming v.incoming_rep, x,
    (s.endpointAdjustment v.leave v.outgoing v.outgoing_rep)⁻¹⟩

theorem leafVisitTransition_source (v : s.FullVisit) (x : Syllable p)
    (i : ι) (base : s.FullStar) (hv : v.vertex = s.fullLeafCoset i base)
    (hx : s.fullLeaf i (x.2 : G) = v.increment)
    (hentry : s.entryPort v ∈ s.portBag v.vertex) (hexit : s.exitPort v ∈ s.portBag v.vertex) :
    (s.leafVisitTransition v x).source =
      (s.leafPortValue i base (s.entryPort v))⁻¹ * s.leafPortValue i base (s.exitPort v) := by
  have hl := s.leaf_endpoint_adjustment i base v.enter v.incoming v.incoming_rep (hv ▸ hentry)
  have hr := s.leaf_endpoint_adjustment i base v.leave v.outgoing v.outgoing_rep (hv ▸ hexit)
  apply s.fullLeaf_injective i
  simp only [leafVisitTransition, LeafTransition.source, map_mul, Subgroup.coe_inv, map_inv,
    hl, hr, hx, CosetVisit.increment, s.fullLeaf_leafPortValue i base _ (hv ▸ hentry),
    s.fullLeaf_leafPortValue i base _ (hv ▸ hexit)]
  unfold entryPort exitPort
  group

theorem leafVisitTransition_target (v : s.FullVisit) (x : Syllable p) :
    (s.leafVisitTransition v x).target = s.visitCorrection v ((p x.1).value x.2) := by
  simp only [leafVisitTransition, LeafTransition.target, visitCorrection, map_inv]
  rfl

/-- The local transition graph is obtained from the two ports of every visit. -/
def visitGraph {E : Type*} (v : E → s.FullVisit) : VisitGraph s.Port E :=
  ⟨fun a => s.entryPort (v a), fun a => s.exitPort (v a)⟩

/-- At any owner vertex the adjusted labels admit the data needed by the
local gluing lemma. The size bound counts visits, including repeated ports. -/
theorem visitLocalData {E : Type*} [Fintype E] {L : ℕ} (hcard : Fintype.card E ≤ L)
    (o : s.FullVertex) (v : E → s.FullVisit) (y : E → D)
    (howner : ∀ a, (v a).vertex = o) (hvalue : ∀ a, s.HasVisitValue (v a) (y a))
    (hentry : ∀ a, s.entryPort (v a) ∈ s.portBag o)
    (hexit : ∀ a, s.exitPort (v a) ∈ s.portBag o) :
    LocalVisitData (s.visitGraph v) (fun a => s.visitCorrection (v a) (y a)) p edge L := by
  rcases o with o | ⟨i, o⟩
  · obtain ⟨base, rfl⟩ := Quotient.exists_rep o
    exact LocalVisitData.center (s.centerPortValue base) fun a =>
      s.corrected_center_value (v a) (y a) base (howner a) (hvalue a)
        ((howner a).symm ▸ hentry a) ((howner a).symm ▸ hexit a)
  · obtain ⟨base, rfl⟩ := Quotient.exists_rep o
    have hfact (a : E) : ∃ x : Syllable p, s.fullLeaf i (x.2 : G) = (v a).increment ∧
        (p x.1).value x.2 = y a := by
      simpa only [HasVisitValue, howner a] using hvalue a
    choose x hx hy using hfact
    refine LocalVisitData.leaf inferInstance hcard (fun a => s.leafVisitTransition (v a) (x a))
      (s.leafPortValue i base) (fun a => ?_) (fun a => ?_)
    · exact s.leafVisitTransition_source (v a) (x a) i base (howner a) (hx a)
        ((howner a).symm ▸ hentry a) ((howner a).symm ▸ hexit a)
    · rw [s.leafVisitTransition_target, hy]

end RamseyGroups.SubgroupProfile.StarData
