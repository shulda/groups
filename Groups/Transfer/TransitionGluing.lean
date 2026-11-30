module

public import Groups.Transfer.LeafTransitions
public import Groups.Transfer.TreeGluing
public import Groups.Transfer.VisitWalks

@[expose] public section

/-!
# Profile labels of glued walks

A local leaf graph with at most `L` transitions admits a potential for the
profile labels. Together with a homomorphic potential at each centre, the
local potentials glue along the ambient tree. The resulting potential
evaluates every closed walk to one.
-/

namespace RamseyGroups
namespace Transfer

open SubgroupProfile

variable {X E J G D : Type*} [Group G] [Group D]

/-- At most one visit per path is used in each leaf. The number of paths is the
bound on the number of transition IDs in its local graph. -/
theorem exists_leaf_potential (Γ : VisitGraph X E) [Fintype E]
    {p : J → SubgroupProfile G D} {edge : J} {L : ℕ}
    (hprod : ReflectsProducts p (2 * L)) (hcard : Fintype.card E ≤ L)
    (t : E → LeafTransition p edge) (rep : X → G)
    (hsrc : ∀ e, (t e).source = (rep (Γ.src e))⁻¹ * rep (Γ.dst e)) :
    ∃ f : X → D, ∀ e, (t e).target = (f (Γ.src e))⁻¹ * f (Γ.dst e) := by
  have hclosed : ∀ {x w}, Γ.IsWalk x w x →
      VisitGraph.walkValue (fun e => (t e).target) w = 1 := by
    apply Γ.closed_of_short hcard
    intro x w hw hlen
    let oriented (e : VisitGraph.Traversal E) := if e.2 then (t e.1).reverse else t e.1
    have hs (e : VisitGraph.Traversal E) :
        (oriented e).source = VisitGraph.directedValue (fun a => (t a).source) e := by
      rcases e with ⟨e, b⟩
      cases b <;> simp [oriented, VisitGraph.directedValue]
    have ht (e : VisitGraph.Traversal E) :
        (oriented e).target = VisitGraph.directedValue (fun a => (t a).target) e := by
      rcases e with ⟨e, b⟩
      cases b <;> simp [oriented, VisitGraph.directedValue]
    have hsource : ((w.map oriented).map LeafTransition.source).prod = 1 := by
      rw [List.map_map]
      simpa only [Function.comp_def, hs, inv_mul_cancel, VisitGraph.walkValue] using
        hw.walkValue_eq (fun a => (t a).source) rep hsrc
    have htarget := LeafTransition.targetProduct_eq_one hprod (w.map oriented)
      (by simpa using hlen) hsource
    rw [List.map_map] at htarget
    simpa only [Function.comp_def, ht, VisitGraph.walkValue] using htarget
  obtain ⟨f, hf⟩ := Γ.exists_potential_of_closed (fun e => (t e).target) hclosed
  refine ⟨f, fun e => ?_⟩
  rw [← hf e, inv_mul_cancel_left]

variable {V : Type*} {T : SimpleGraph V}

/-- Once the local potentials have been found, the product along every
closed walk in the graph of glued transitions is one. -/
theorem closed_transition_value (hT : T.IsTree) (bag : V → Set X)
    (port : T.Dart → X) (port_symm : ∀ d, port d.symm = port d)
    (inter : ∀ ⦃i j x⦄, i ≠ j → x ∈ bag i → x ∈ bag j →
      ∃ h : T.Adj i j, x = port ⟨(i, j), h⟩)
    (Γ : VisitGraph X E) (owner : E → V) (label : E → D)
    (inc : ∀ e, Γ.src e ∈ bag (owner e) ∧ Γ.dst e ∈ bag (owner e))
    (localValue : V → X → D)
    (labels : ∀ e, label e = (localValue (owner e) (Γ.src e))⁻¹ *
      localValue (owner e) (Γ.dst e)) :
    ∀ {x w}, Γ.IsWalk x w x → VisitGraph.walkValue label w = 1 := by
  obtain ⟨f, hf⟩ := exists_glued_potential hT bag port port_symm inter localValue
  intro x w hw
  rw [hw.walkValue_eq label f (fun e => (labels e).trans
    (hf (owner e) (Γ.src e) (Γ.dst e) (inc e).1 (inc e).2).symm), inv_mul_cancel]

/-- The transition graph at one vertex of the Bass–Serre tree. -/
def localVisits (Γ : VisitGraph X E) (owner : E → V) (v : V) :
    VisitGraph X {e : E // owner e = v} :=
  ⟨fun e => Γ.src e, fun e => Γ.dst e⟩

/-- A centre comes with its own potential. A leaf has a finite family of
visits with two corrections in the attaching edge subgroup. -/
inductive LocalVisitData (Γ : VisitGraph X E) (label : E → D)
    (p : J → SubgroupProfile G D) (edge : J) (L : ℕ) : Prop
  | center (f : X → D)
      (labels : ∀ e, label e = (f (Γ.src e))⁻¹ * f (Γ.dst e))
  | leaf (finite : Fintype E) (count : @Fintype.card E finite ≤ L)
      (t : E → LeafTransition p edge) (rep : X → G)
      (source_eq : ∀ e, (t e).source = (rep (Γ.src e))⁻¹ * rep (Γ.dst e))
      (target_eq : ∀ e, label e = (t e).target)

theorem LocalVisitData.exists_potential {Γ : VisitGraph X E} {label : E → D}
    {p : J → SubgroupProfile G D} {edge : J} {L : ℕ}
    (hd : LocalVisitData Γ label p edge L) (hp : ReflectsProducts p (2 * L)) :
    ∃ f : X → D, ∀ e, label e = (f (Γ.src e))⁻¹ * f (Γ.dst e) := by
  cases hd with
  | center f hf => exact ⟨f, hf⟩
  | leaf hfinite hcount t rep hs ht =>
    let _ := hfinite
    obtain ⟨f, hf⟩ := exists_leaf_potential Γ hp hcount t rep hs
    exact ⟨f, fun e => (ht e).trans (hf e)⟩

/-- A closed walk through the glued local graphs has trivial profile value.
The geometric input consists of the tree and its one-point identifications. -/
theorem closed_transition_value_of_local_data (hT : T.IsTree) (bag : V → Set X)
    (port : T.Dart → X) (port_symm : ∀ d, port d.symm = port d)
    (inter : ∀ ⦃i j x⦄, i ≠ j → x ∈ bag i → x ∈ bag j →
      ∃ h : T.Adj i j, x = port ⟨(i, j), h⟩)
    (Γ : VisitGraph X E) (owner : E → V) (label : E → D)
    (inc : ∀ e, Γ.src e ∈ bag (owner e) ∧ Γ.dst e ∈ bag (owner e))
    {p : J → SubgroupProfile G D} {edge : J} {L : ℕ} (hp : ReflectsProducts p (2 * L))
    (localData : ∀ v, LocalVisitData (localVisits Γ owner v) (fun e => label e) p edge L) :
    ∀ {x w}, Γ.IsWalk x w x → VisitGraph.walkValue label w = 1 := by
  choose f hf using fun v => (localData v).exists_potential hp
  exact closed_transition_value hT bag port port_symm inter Γ owner label inc f
    (fun e => hf (owner e) ⟨e, rfl⟩)

end Transfer
end RamseyGroups
