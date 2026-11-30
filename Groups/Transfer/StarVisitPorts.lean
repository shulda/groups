module

public import Groups.Transfer.StarLocalLabels
public import Groups.Transfer.CosetVisits

@[expose] public section

/-! Edges and word junctions give the ports for gluing vertex potentials. -/

namespace RamseyGroups.SubgroupProfile.StarData

open Transfer StarAmalgam

universe u v w
variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable {p : J → SubgroupProfile G D} {edge : J}
variable (s : StarData (ι := ι) (C := C) p edge)

abbrev FullGraph := cosetGraph s.attach (fun _ => (p edge).domain.subtype)
abbrev FullVertex := CosetVertex s.attach (fun _ => (p edge).domain.subtype)
abbrev FullVisit := CosetVisit s.attach (fun _ => (p edge).domain.subtype)
abbrev Port := s.FullGraph.edgeSet ⊕ s.FullStar

/-- Edge ports belong to both endpoints; a junction belongs to one centre. -/
def portBag (v : s.FullVertex) : Set s.Port :=
  {a | match a with
    | .inl e => v ∈ e.1
    | .inr g => v = s.fullCentralCoset g}

def dartPort (d : s.FullGraph.Dart) : s.Port :=
  .inl ⟨s(d.fst, d.snd), s.FullGraph.mem_edgeSet.mpr d.adj⟩

@[simp] theorem dartPort_symm (d : s.FullGraph.Dart) : s.dartPort d.symm = s.dartPort d := by
  apply congrArg Sum.inl
  exact Subtype.ext Sym2.eq_swap

theorem portBag_inter {i j : s.FullVertex} {x : s.Port} (hne : i ≠ j)
    (hi : x ∈ s.portBag i) (hj : x ∈ s.portBag j) :
    ∃ h : s.FullGraph.Adj i j, x = s.dartPort ⟨(i, j), h⟩ := by
  cases x with
  | inl e =>
    have he := (Sym2.mem_and_mem_iff hne).mp ⟨hi, hj⟩
    exact ⟨s.FullGraph.mem_edgeSet.mp (he ▸ e.2), congrArg Sum.inl (Subtype.ext he)⟩
  | inr g => exact (hne (hi.trans hj.symm)).elim

/-- Choose a single representative of each literal edge. -/
noncomputable def edgeRep (e : s.FullGraph.edgeSet) : s.FullStar :=
  Quotient.out ((edgeCosetEquiv s.attach (fun _ => (p edge).domain.subtype)
    s.attach_inj (fun _ => (p edge).domain.subtype_injective)).symm e).2

theorem edgeRep_represents (e : s.FullGraph.edgeSet) : RepresentsEdge e.1 (s.edgeRep e) := by
  let E := edgeCosetEquiv s.attach (fun _ => (p edge).domain.subtype)
    s.attach_inj (fun _ => (p edge).domain.subtype_injective)
  let a := E.symm e
  refine ⟨a.1, ?_⟩
  have he : s.fullEdgeCoset a.1 (s.edgeRep e) = a := by
    change Sigma.mk a.1 (Quotient.mk'' (Quotient.out a.2)) = a
    rw [Quotient.out_eq']
  have h := congrArg Subtype.val ((congrArg E he).trans (E.apply_symm_apply e))
  exact h.symm

/-- The selected representative for either kind of port. -/
noncomputable def portRep : s.Port → s.FullStar
  | .inl e => s.edgeRep e
  | .inr g => g

theorem representsEdge_adj {e : Sym2 s.FullVertex} {g : s.FullStar}
    (he : RepresentsEdge e g) : e ∈ s.FullGraph.edgeSet := by
  obtain ⟨i, rfl⟩ := he
  exact s.FullGraph.mem_edgeSet.mpr (cosetGraph_adj _ _ i g)

theorem represents_of_mem_edge {e : Sym2 s.FullVertex} {v : s.FullVertex} {g : s.FullStar}
    (he : RepresentsEdge e g) (hv : v ∈ e) : Represents v g := by
  obtain ⟨i, rfl⟩ := he
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl

theorem portRep_represents {v : s.FullVertex} {a : s.Port}
    (ha : a ∈ s.portBag v) : Represents v (s.portRep a) := by
  cases a with
  | inl e => exact s.represents_of_mem_edge (s.edgeRep_represents e) ha
  | inr g =>
    change v = s.fullCentralCoset g at ha
    subst v
    rfl

/-- Both representatives of an edge have the same coset of its edge group. -/
theorem edgeCoset_eq_of_representsEdge {e : Sym2 s.FullVertex} {g h : s.FullStar}
    (hg : RepresentsEdge e g) (hh : RepresentsEdge e h) :
    ∃ i, e = s(s.fullCentralCoset g, s.fullLeafCoset i g) ∧
      s.fullEdgeCoset i g = s.fullEdgeCoset i h := by
  obtain ⟨i, hi⟩ := hg
  obtain ⟨j, hj⟩ := hh
  have hCg : s.fullCentralCoset g ∈ s(s.fullCentralCoset h, s.fullLeafCoset j h) :=
    hj ▸ (hi.symm ▸ (Sym2.mem_iff.mpr (Or.inl rfl)))
  have hPg : s.fullLeafCoset i g ∈ s(s.fullCentralCoset h, s.fullLeafCoset j h) :=
    hj ▸ (hi.symm ▸ (Sym2.mem_iff.mpr (Or.inr rfl)))
  rcases Sym2.mem_iff.mp hCg with hC | hC
  · rcases Sym2.mem_iff.mp hPg with hP | hP
    · cases hP
    · have hij : i = j := congrArg Sigma.fst (Sum.inr.inj hP)
      subst j
      refine ⟨i, hi, ?_⟩
      exact (edgeCoset_eq_iff_same_endpoints s.attach (fun _ => (p edge).domain.subtype)
        s.attach_inj (fun _ => (p edge).domain.subtype_injective) i g h).2 ⟨hC, hP⟩
  · cases hC

/-- Changing the representative at a given edge gives one correction usable
on both sides of that edge. -/
theorem exists_edge_adjustment {e : s.FullGraph.edgeSet} {g : s.FullStar}
    (hg : RepresentsEdge e.val g) :
    ∃ (i : ι) (a : (p edge).domain),
      e.val = s(s.fullCentralCoset g, s.fullLeafCoset i g) ∧
      s.fullCenter (s.attach i a) = (s.edgeRep e)⁻¹ * g ∧
      s.fullLeaf i (a : G) = (s.edgeRep e)⁻¹ * g := by
  obtain ⟨i, hi, heq⟩ := s.edgeCoset_eq_of_representsEdge hg (s.edgeRep_represents e)
  exact ⟨i, s.edgeAdjustment i (s.edgeRep e) g heq.symm, hi,
    s.edgeAdjustment_center i (s.edgeRep e) g heq.symm,
    s.edgeAdjustment_leaf i (s.edgeRep e) g heq.symm⟩

/-- The port of an endpoint is its edge when present, and otherwise its
representative at the central junction of two product factors. -/
def endpointPort (g : s.FullStar) (e : Option (Sym2 s.FullVertex))
    (rep : ∀ x ∈ e, RepresentsEdge x g) : s.Port :=
  match e with
  | none => .inr g
  | some edge => .inl ⟨edge, s.representsEdge_adj (rep edge (by simp))⟩

def entryPort (v : s.FullVisit) : s.Port :=
  s.endpointPort v.enter v.incoming v.incoming_rep

def exitPort (v : s.FullVisit) : s.Port :=
  s.endpointPort v.leave v.outgoing v.outgoing_rep

theorem endpointPort_mem_bag (v : s.FullVertex) (g : s.FullStar)
    (e : Option (Sym2 s.FullVertex)) (rep : ∀ x ∈ e, RepresentsEdge x g)
    (inc : ∀ x ∈ e, v ∈ x) (junction : e = none → v = s.fullCentralCoset g) :
    s.endpointPort g e rep ∈ s.portBag v := by
  cases e with
  | none => exact junction rfl
  | some edge => exact inc edge (by simp)

theorem ports_consecutive (v w : s.FullVisit)
    (h : v.leave = w.enter ∧ v.outgoing = w.incoming) :
    s.exitPort v = s.entryPort w := by
  unfold exitPort entryPort
  cases v with
  | mk v₁ a b inc₁ out₁ h₁ h₂ h₃ h₄ h₅ h₆ =>
    cases w with
    | mk v₂ c d inc₂ out₂ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ =>
      simp only at *
      obtain rfl := h.1
      obtain rfl := h.2
      rfl

/-- The chosen representative of a port and the one used in the visit differ
by an element of the common edge group. At a junction the correction is one. -/
theorem exists_endpoint_adjustment (g : s.FullStar) (e : Option (Sym2 s.FullVertex))
    (rep : ∀ x ∈ e, RepresentsEdge x g) :
    ∃ (a : (p edge).domain),
      (e = none → a = 1 ∧ s.portRep (s.endpointPort g e rep) = g) ∧
      ∀ x ∈ e, ∃ i,
        x = s(s.fullCentralCoset g, s.fullLeafCoset i g) ∧
        s.fullCenter (s.attach i a) = (s.portRep (s.endpointPort g e rep))⁻¹ * g ∧
        s.fullLeaf i (a : G) = (s.portRep (s.endpointPort g e rep))⁻¹ * g := by
  cases e with
  | none => exact ⟨1, fun _ => ⟨rfl, rfl⟩, fun x hx => (Option.not_mem_none x hx).elim⟩
  | some x =>
      let e : s.FullGraph.edgeSet := ⟨x, s.representsEdge_adj (rep x (by simp))⟩
      obtain ⟨i, a, hi, hcent, hleaf⟩ := s.exists_edge_adjustment (e := e) (rep x (by simp))
      refine ⟨a, fun h => (Option.some_ne_none _ h).elim, ?_⟩
      intro y hy
      have he : x = y := by simpa using hy
      subst y
      exact ⟨i, hi, hcent, hleaf⟩

/-- Corrections for consecutive visits agree because the same representatives
and the same edge port occur on both visits. -/
noncomputable def endpointAdjustment (g : s.FullStar) (e : Option (Sym2 s.FullVertex))
    (rep : ∀ x ∈ e, RepresentsEdge x g) : (p edge).domain :=
  (s.exists_endpoint_adjustment g e rep).choose

theorem endpointAdjustment_spec (g : s.FullStar) (e : Option (Sym2 s.FullVertex))
    (rep : ∀ x ∈ e, RepresentsEdge x g) :
    let a := s.endpointAdjustment g e rep
    (e = none → a = 1 ∧ s.portRep (s.endpointPort g e rep) = g) ∧
      ∀ x ∈ e, ∃ i,
        x = s(s.fullCentralCoset g, s.fullLeafCoset i g) ∧
        s.fullCenter (s.attach i a) = (s.portRep (s.endpointPort g e rep))⁻¹ * g ∧
        s.fullLeaf i (a : G) = (s.portRep (s.endpointPort g e rep))⁻¹ * g :=
  (s.exists_endpoint_adjustment g e rep).choose_spec

noncomputable def visitCorrection (v : s.FullVisit) (value : D) : D :=
  (p edge).value (s.endpointAdjustment v.enter v.incoming v.incoming_rep) * value *
    ((p edge).value (s.endpointAdjustment v.leave v.outgoing v.outgoing_rep))⁻¹

theorem endpointAdjustment_consecutive (v w : s.FullVisit)
    (h : v.leave = w.enter ∧ v.outgoing = w.incoming) :
    s.endpointAdjustment v.leave v.outgoing v.outgoing_rep =
      s.endpointAdjustment w.enter w.incoming w.incoming_rep := by
  cases v
  cases w
  dsimp only at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Interior corrections cancel in order along a path. The correction of an
endpoint that is already a junction is one. -/
theorem visitCorrection_product (v : s.FullVisit × D) (rest : List (s.FullVisit × D))
    (hchain : (v :: rest).IsChain
      (fun a b => a.1.leave = b.1.enter ∧ a.1.outgoing = b.1.incoming)) :
    let last := (v :: rest).getLast (by simp)
    ((v :: rest).map (fun a => s.visitCorrection a.1 a.2)).prod =
      (p edge).value (s.endpointAdjustment v.1.enter v.1.incoming v.1.incoming_rep) *
      (((v :: rest).map Prod.snd).prod) *
      ((p edge).value
        (s.endpointAdjustment last.1.leave last.1.outgoing last.1.outgoing_rep))⁻¹ := by
  induction rest generalizing v with
  | nil => simp [visitCorrection]
  | cons w rest ih =>
      obtain ⟨h, hc⟩ := List.isChain_cons_cons.mp hchain
      simp only [List.map_cons, List.prod_cons, List.getLast_cons_cons] at *
      rw [ih _ hc, visitCorrection, ← s.endpointAdjustment_consecutive v.1 w.1 h]
      group

theorem visitCorrection_product_of_junctions (v : s.FullVisit × D)
    (rest : List (s.FullVisit × D))
    (hchain : (v :: rest).IsChain
      (fun a b => a.1.leave = b.1.enter ∧ a.1.outgoing = b.1.incoming))
    (hfirst : v.1.incoming = none)
    (hlast : ((v :: rest).getLast (by simp)).1.outgoing = none) :
    ((v :: rest).map (fun a => s.visitCorrection a.1 a.2)).prod =
      ((v :: rest).map Prod.snd).prod := by
  rw [s.visitCorrection_product v rest hchain]
  rw [((s.endpointAdjustment_spec _ _ _).1 hfirst).1,
    ((s.endpointAdjustment_spec _ _ _).1 hlast).1]
  simp

end RamseyGroups.SubgroupProfile.StarData
