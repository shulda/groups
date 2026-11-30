module

public import Groups.Transfer.StarVisitValues
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Number visits by their segment and position, then glue their transition walks. -/

namespace RamseyGroups

namespace Transfer.VisitGraph

variable {X E W : Type*}

private theorem isWalk_flatMap_of_chain (Γ : VisitGraph X E)
    (block : W → List (Traversal E)) (src dst : W → X)
    (walk : ∀ a, Γ.IsWalk (src a) (block a) (dst a))
    {xs : List W} (hne : xs ≠ []) (hc : xs.IsChain (fun a b => dst a = src b))
    {x y : X} (hx : ∀ a ∈ xs.head?, src a = x) (hy : ∀ a ∈ xs.getLast?, dst a = y) :
    Γ.IsWalk x (xs.flatMap block) y := by
  induction xs generalizing x y with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    have he := hx a (by simp)
    simp only [List.flatMap_cons]
    rw [← he]
    apply (walk a).append
    cases xs with
    | nil =>
      have hz := hy a (by simp)
      simpa only [List.flatMap_nil, ← hz] using IsWalk.nil (Γ := Γ) (dst a)
    | cons b xs =>
      obtain ⟨hab, hbc⟩ := List.isChain_cons_cons.mp hc
      apply ih (by simp) hbc (x := dst a)
      · simpa only [List.head?_cons, Option.mem_some, forall_eq'] using hab.symm
      · simpa only [List.getLast?_cons_cons] using hy

private theorem isWalk_of_forward_chain (Γ : VisitGraph X E) {edges : List E}
    (hne : edges ≠ []) (hc : edges.IsChain (fun a b => Γ.dst a = Γ.src b))
    {x y : X} (hx : ∀ a ∈ edges.head?, Γ.src a = x) (hy : ∀ a ∈ edges.getLast?, Γ.dst a = y) :
    Γ.IsWalk x (edges.map fun a => (a, false)) y := by
  have hm : edges.flatMap (fun a => [(a, false)]) = edges.map (fun a => (a, false)) := by
    clear hne hc hx hy
    induction edges with
    | nil => rfl
    | cons a edges ih => simp only [List.flatMap_cons, ih, List.singleton_append, List.map_cons]
  rw [← hm]
  exact Γ.isWalk_flatMap_of_chain _ _ _ (fun a => Γ.oneEdge (a, false)) hne hc hx hy

end Transfer.VisitGraph

namespace SubgroupProfile.StarData

open Transfer StarAmalgam

universe u v w
variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable {p : J → SubgroupProfile G D} {edge : J}
variable (s : StarData (ι := ι) (C := C) p edge)

/-- A labelled path through the full coset tree. The first and last representatives
are the junctions with other segments. A simple path visits each owner at most once. -/
structure VisitSegment where
  start : s.FullStar
  finish : s.FullStar
  visits : List (s.FullVisit × D)
  nonempty : visits ≠ []
  chain : visits.IsChain (fun a b => a.1.leave = b.1.enter ∧ a.1.outgoing = b.1.incoming)
  first : ∀ a ∈ visits.head?, a.1.enter = start ∧ a.1.incoming = none
  last : ∀ a ∈ visits.getLast?, a.1.leave = finish ∧ a.1.outgoing = none
  distinct : (visits.map fun a => a.1.vertex).Nodup
  entryJunction : ∀ a ∈ visits, a.1.incoming = none → a.1.vertex = s.fullCentralCoset a.1.enter
  exitJunction : ∀ a ∈ visits, a.1.outgoing = none → a.1.vertex = s.fullCentralCoset a.1.leave

namespace VisitSegment

variable {s}

def targetProduct (seg : s.VisitSegment) : D := (seg.visits.map Prod.snd).prod

end VisitSegment

/-- An occurrence is specified by a segment number and a visit number within it. -/
abbrev VisitOccurrence (segments : List s.VisitSegment) :=
  Σ i : Fin segments.length, Fin (segments[i.1].visits.length)

variable {s}

/-- The visit and its value at a given occurrence. -/
def occurrenceVisit {segments : List s.VisitSegment} (a : s.VisitOccurrence segments) : s.FullVisit × D :=
  segments[a.1.1].visits[a.2.1]

def occurrenceOwner {segments : List s.VisitSegment} (a : s.VisitOccurrence segments) : s.FullVertex :=
  (occurrenceVisit a).1.vertex

def occurrenceGraph (segments : List s.VisitSegment) : VisitGraph s.Port (s.VisitOccurrence segments) :=
  s.visitGraph (fun a => (occurrenceVisit a).1)

noncomputable def occurrenceLabel {segments : List s.VisitSegment} (a : s.VisitOccurrence segments) : D :=
  s.visitCorrection (occurrenceVisit a).1 (occurrenceVisit a).2

/-- An occurrence is incident to its owner's two ports. -/
theorem occurrenceGraph_incident {segments : List s.VisitSegment} (a : s.VisitOccurrence segments) :
    (occurrenceGraph segments).src a ∈ s.portBag (occurrenceOwner a) ∧
      (occurrenceGraph segments).dst a ∈ s.portBag (occurrenceOwner a) := by
  let seg := segments[a.1.1]
  let visit := (occurrenceVisit a).1
  have ha : (occurrenceVisit a) ∈ seg.visits := List.getElem_mem (l := seg.visits) a.2.2
  exact ⟨s.endpointPort_mem_bag visit.vertex visit.enter visit.incoming visit.incoming_rep
    visit.incoming_inc (seg.entryJunction _ ha),
    s.endpointPort_mem_bag visit.vertex visit.leave visit.outgoing visit.outgoing_rep
      visit.outgoing_inc (seg.exitJunction _ ha)⟩

/-- In a single segment, each owner determines its visit position. -/
private theorem occurrenceOwner_injective_in_segment {segments : List s.VisitSegment}
    (i : Fin segments.length) :
    Function.Injective (fun j : Fin (segments[i.1].visits.length) =>
      occurrenceOwner (⟨i, j⟩ : s.VisitOccurrence segments)) := by
  apply List.nodup_ofFn.mp
  rw [show (fun j => occurrenceOwner (⟨i, j⟩ : s.VisitOccurrence segments)) =
      (fun a : s.FullVisit × D => a.1.vertex) ∘ (fun j => segments[i.1].visits[j.1]) from rfl,
    ← List.map_ofFn, List.ofFn_getElem]
  exact segments[i.1].distinct

/-- There are at most as many occurrences at any one owner as there are segments. -/
@[instance_reducible]
noncomputable def occurrenceFiberFintype (segments : List s.VisitSegment) (v : s.FullVertex) :
    Fintype {a : s.VisitOccurrence segments // occurrenceOwner a = v} :=
  Fintype.ofFinite _

theorem card_occurrenceFiber_le (segments : List s.VisitSegment) (v : s.FullVertex) :
    @Fintype.card _ (occurrenceFiberFintype segments v) ≤ segments.length := by
  let := occurrenceFiberFintype segments v
  have hi : Function.Injective (fun a : {a : s.VisitOccurrence segments // occurrenceOwner a = v} =>
      a.1.1) := by
    rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ he
    dsimp only at he
    subst j
    have hab := occurrenceOwner_injective_in_segment i (ha.trans hb.symm)
    subst b
    rfl
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

private def segmentOccurrences (segments : List s.VisitSegment) (i : Fin segments.length) :
    List (s.VisitOccurrence segments) := List.ofFn (fun j => ⟨i, j⟩)

private theorem segmentOccurrences_map (segments : List s.VisitSegment) (i : Fin segments.length) :
    (segmentOccurrences segments i).map occurrenceVisit = segments[i.1].visits := by
  rw [segmentOccurrences, List.map_ofFn]
  exact List.ofFn_getElem

private def segmentWalk (segments : List s.VisitSegment) (i : Fin segments.length) :
    List (VisitGraph.Traversal (s.VisitOccurrence segments)) :=
  (segmentOccurrences segments i).map (fun a => (a, false))

private theorem endpointPort_of_none (g : s.FullStar) (e : Option (Sym2 s.FullVertex))
    (rep : ∀ x ∈ e, RepresentsEdge x g) (he : e = none) :
    s.endpointPort g e rep = Sum.inr g := by
  subst e
  rfl

private theorem isWalk_segment (segments : List s.VisitSegment) (i : Fin segments.length) :
    (occurrenceGraph segments).IsWalk (.inr segments[i.1].start) (segmentWalk segments i)
      (.inr segments[i.1].finish) := by
  apply VisitGraph.isWalk_of_forward_chain
  · intro hn
    have hv := segmentOccurrences_map segments i
    rw [hn, List.map_nil] at hv
    exact segments[i.1].nonempty hv.symm
  · have hc := segments[i.1].chain
    rw [← segmentOccurrences_map segments i, List.isChain_map] at hc
    exact hc.imp (fun a b hab => s.ports_consecutive (occurrenceVisit a).1 (occurrenceVisit b).1 hab)
  · intro a ha
    have hv : occurrenceVisit a ∈ segments[i.1].visits.head? := by
      rw [← segmentOccurrences_map segments i, List.head?_map]
      exact Option.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨hstart, hn⟩ := segments[i.1].first _ hv
    change s.endpointPort _ _ _ = _
    exact (endpointPort_of_none _ _ _ hn).trans (congrArg Sum.inr hstart)
  · intro a ha
    have hv : occurrenceVisit a ∈ segments[i.1].visits.getLast? := by
      rw [← segmentOccurrences_map segments i, List.getLast?_map]
      exact Option.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨hfinish, hn⟩ := segments[i.1].last _ hv
    change s.endpointPort _ _ _ = _
    exact (endpointPort_of_none _ _ _ hn).trans (congrArg Sum.inr hfinish)

private theorem walkValue_segment (segments : List s.VisitSegment) (i : Fin segments.length) :
    VisitGraph.walkValue occurrenceLabel (segmentWalk segments i) = segments[i.1].targetProduct := by
  let seg := segments[i.1]
  have he : VisitGraph.walkValue occurrenceLabel (segmentWalk segments i) =
      (seg.visits.map (fun a => s.visitCorrection a.1 a.2)).prod := by
    change ((_ : List (VisitGraph.Traversal (s.VisitOccurrence segments))).map
      (VisitGraph.directedValue occurrenceLabel)).prod = _
    rw [segmentWalk, List.map_map, ← segmentOccurrences_map segments i, List.map_map]
    rfl
  rw [he]
  cases hv : seg.visits with
  | nil => exact (seg.nonempty hv).elim
  | cons a rest =>
    have hc : (a :: rest).IsChain (fun a b : s.FullVisit × D =>
        a.1.leave = b.1.enter ∧ a.1.outgoing = b.1.incoming) := hv ▸ seg.chain
    have hf : a.1.incoming = none := (seg.first a (by simp [hv])).2
    have hl : ((a :: rest).getLast (by simp)).1.outgoing = none :=
      (seg.last _ (by rw [hv]; exact List.getLast_mem_getLast? (by simp))).2
    change _ = (seg.visits.map Prod.snd).prod
    rw [hv]
    exact s.visitCorrection_product_of_junctions a rest hc hf hl

private def circuitWalk (segments : List s.VisitSegment) :
    List (VisitGraph.Traversal (s.VisitOccurrence segments)) :=
  (List.finRange segments.length).flatMap (segmentWalk segments)

private theorem segmentRange_map (segments : List s.VisitSegment) :
    (List.finRange segments.length).map (fun i => segments[i.1]) = segments := by
  rw [← List.ofFn_eq_map]
  exact List.ofFn_getElem

private theorem isWalk_circuit (segments : List s.VisitSegment) {g : s.FullStar}
    (hne : segments ≠ []) (hc : segments.IsChain (fun a b => a.finish = b.start))
    (hf : ∀ a ∈ segments.head?, a.start = g) (hl : ∀ a ∈ segments.getLast?, a.finish = g) :
    (occurrenceGraph segments).IsWalk (.inr g) (circuitWalk segments) (.inr g) := by
  apply VisitGraph.isWalk_flatMap_of_chain _ _ (fun i => Sum.inr segments[i.1].start)
    (fun i => Sum.inr segments[i.1].finish) (isWalk_segment segments)
  · intro hn
    have hm := segmentRange_map segments
    rw [hn, List.map_nil] at hm
    exact hne hm.symm
  · rw [← segmentRange_map segments, List.isChain_map] at hc
    exact hc.imp (fun _ _ h => congrArg Sum.inr h)
  · intro i hi
    apply congrArg Sum.inr
    apply hf
    have hh : segments[i.1] ∈ (List.finRange segments.length).head?.map
        (fun i => segments[i.1]) := Option.mem_map.mpr ⟨i, hi, rfl⟩
    rwa [← List.head?_map, segmentRange_map segments] at hh
  · intro i hi
    apply congrArg Sum.inr
    apply hl
    have hh : segments[i.1] ∈ (List.finRange segments.length).getLast?.map
        (fun i => segments[i.1]) := Option.mem_map.mpr ⟨i, hi, rfl⟩
    rwa [← List.getLast?_map, segmentRange_map segments] at hh

private theorem walkValue_circuit (segments : List s.VisitSegment) :
    VisitGraph.walkValue occurrenceLabel (circuitWalk segments) =
      (segments.map VisitSegment.targetProduct).prod := by
  have hh (indices : List (Fin segments.length)) :
      VisitGraph.walkValue occurrenceLabel (indices.flatMap (segmentWalk segments)) =
        (indices.map (fun i => segments[i.1].targetProduct)).prod := by
    induction indices with
    | nil => rfl
    | cons i indices ih =>
      rw [List.flatMap_cons, VisitGraph.walkValue_append, List.map_cons, List.prod_cons,
        walkValue_segment, ih]
  rw [circuitWalk, hh]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun l : List s.VisitSegment => (l.map VisitSegment.targetProduct).prod)
      (segmentRange_map segments)

/-- The ordered labels on a closed list of segments multiply to one whenever
all owner graphs have the required local transition data. -/
theorem visitCircuit_targetProduct_eq_one (segments : List s.VisitSegment) {g : s.FullStar}
    (hc : segments.IsChain (fun a b => a.finish = b.start))
    (hf : ∀ a ∈ segments.head?, a.start = g) (hl : ∀ a ∈ segments.getLast?, a.finish = g)
    {L : ℕ} (hp : ReflectsProducts p (2 * L))
    (localData : ∀ v, LocalVisitData (localVisits (occurrenceGraph segments) occurrenceOwner v)
      (fun a => occurrenceLabel a.1) p edge L) :
    (segments.map VisitSegment.targetProduct).prod = 1 := by
  by_cases hn : segments = []
  · simp [hn]
  rw [← walkValue_circuit]
  apply closed_transition_value_of_local_data (cosetGraph_isTree _ _)
    s.portBag s.dartPort s.dartPort_symm
    (fun {_ _ _} hne hi hj => s.portBag_inter hne hi hj) (occurrenceGraph segments) occurrenceOwner
    occurrenceLabel occurrenceGraph_incident hp localData
  exact isWalk_circuit segments hn hc hf hl

/-- A circuit of at most `L` simple segments with labels from the corresponding
vertex profiles has product one under the `2 * L` hypothesis. -/
theorem visitCircuit_targetProduct_eq_one_of_visitValues (segments : List s.VisitSegment)
    {g : s.FullStar} (hc : segments.IsChain (fun a b => a.finish = b.start))
    (hf : ∀ a ∈ segments.head?, a.start = g) (hl : ∀ a ∈ segments.getLast?, a.finish = g)
    {L : ℕ} (hp : ReflectsProducts p (2 * L)) (hs : segments.length ≤ L)
    (hvalue : ∀ seg ∈ segments, ∀ a ∈ seg.visits, s.HasVisitValue a.1 a.2) :
    (segments.map VisitSegment.targetProduct).prod = 1 := by
  apply visitCircuit_targetProduct_eq_one segments hc hf hl hp
  intro v
  let := occurrenceFiberFintype segments v
  exact s.visitLocalData ((card_occurrenceFiber_le segments v).trans hs) v
    (fun a => (occurrenceVisit a.1).1) (fun a => (occurrenceVisit a.1).2)
    (fun a => a.2) (fun a => hvalue segments[a.1.1.1] (List.getElem_mem a.1.1.2)
      (occurrenceVisit a.1) (List.getElem_mem a.1.2.2))
    (fun a => by simpa only [a.2, occurrenceGraph, visitGraph] using (occurrenceGraph_incident a.1).1)
    (fun a => by simpa only [a.2, occurrenceGraph, visitGraph] using (occurrenceGraph_incident a.1).2)

end SubgroupProfile.StarData
end RamseyGroups
