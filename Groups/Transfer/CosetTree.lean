module

public import Groups.Transfer.VirtualFree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section

/-! The bipartite coset tree of a star of groups. -/

namespace RamseyGroups.Transfer.StarAmalgam

open Monoid
open scoped Pointwise

universe u v

variable {ι : Type v} {C : Type u} {P E : ι → Type u}
  [Group C] [∀ i, Group (P i)] [∀ i, Group (E i)]
  (c : ∀ i, E i →* C) (l : ∀ i, E i →* P i)

abbrev CosetVertex :=
  (StarAmalgam c l ⧸ (center c l).range) ⊕ Σ i, StarAmalgam c l ⧸ (leaf c l i).range

/-- The central vertex represented by a group element. -/
def centralCoset (g : StarAmalgam c l) : CosetVertex c l :=
  .inl (g : StarAmalgam c l ⧸ (center c l).range)

/-- The vertex of a specified leaf type represented by a group element. -/
def leafCoset (i : ι) (g : StarAmalgam c l) : CosetVertex c l :=
  .inr ⟨i, (g : StarAmalgam c l ⧸ (leaf c l i).range)⟩

theorem centralCoset_eq_iff (g h : StarAmalgam c l) :
    centralCoset c l g = centralCoset c l h ↔ g⁻¹ * h ∈ (center c l).range := by
  simpa only [centralCoset, Sum.inl.injEq] using
    (QuotientGroup.eq : (g : StarAmalgam c l ⧸ (center c l).range) = h ↔
      g⁻¹ * h ∈ (center c l).range)

theorem leafCoset_eq_iff (i : ι) (g h : StarAmalgam c l) :
    leafCoset c l i g = leafCoset c l i h ↔ g⁻¹ * h ∈ (leaf c l i).range := by
  simpa only [leafCoset, Sum.inr.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq] using
    (QuotientGroup.eq : (g : StarAmalgam c l ⧸ (leaf c l i).range) = h ↔
      g⁻¹ * h ∈ (leaf c l i).range)

theorem edgeCoset_eq_iff_same_endpoints
    (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i))
    (i : ι) (g h : StarAmalgam c l) :
    edgeCoset (MonoidHom.id _) i g = edgeCoset (MonoidHom.id _) i h ↔
      centralCoset c l g = centralCoset c l h ∧ leafCoset c l i g = leafCoset c l i h := by
  rw [edgeCoset_eq_iff, centralCoset_eq_iff, leafCoset_eq_iff, ← Subgroup.mem_inf,
    center_inf_leaf c l hc hl i]
  rfl

/-- Edges join the central and leaf cosets with a common representative. -/
def cosetGraph : SimpleGraph (CosetVertex c l) where
  Adj a b := ∃ i g, (a = centralCoset c l g ∧ b = leafCoset c l i g) ∨
    (b = centralCoset c l g ∧ a = leafCoset c l i g)
  symm := by
    constructor
    rintro a b ⟨i, g, h⟩
    exact ⟨i, g, h.symm⟩
  loopless := by
    constructor
    rintro a ⟨i, g, h | h⟩
    all_goals
      have he := h.1.symm.trans h.2
      simp [centralCoset, leafCoset] at he

theorem cosetGraph_adj (i : ι) (g : StarAmalgam c l) :
    (cosetGraph c l).Adj (centralCoset c l g) (leafCoset c l i g) :=
  ⟨i, g, Or.inl ⟨rfl, rfl⟩⟩

/-- The central endpoint of an edge coset. -/
def edgeCenter (e : EdgeCoset (MonoidHom.id (StarAmalgam c l))) : CosetVertex c l :=
  .inl (Subgroup.quotientMapOfLE (fun _ hx => by
    obtain ⟨x, hx⟩ := hx
    exact ⟨c e.1 x, hx⟩) e.2)

/-- The leaf endpoint of an edge coset. -/
def edgeLeaf (e : EdgeCoset (MonoidHom.id (StarAmalgam c l))) : CosetVertex c l :=
  .inr ⟨e.1, Subgroup.quotientMapOfLE (fun _ hx => by
    rw [edgeImage_eq_leaf] at hx
    obtain ⟨x, hx⟩ := hx
    exact ⟨l e.1 x, hx⟩) e.2⟩

@[simp] theorem edgeCenter_mk (i : ι) (g : StarAmalgam c l) :
    edgeCenter c l (edgeCoset (MonoidHom.id _) i g) = centralCoset c l g := rfl

@[simp] theorem edgeLeaf_mk (i : ι) (g : StarAmalgam c l) :
    edgeLeaf c l (edgeCoset (MonoidHom.id _) i g) = leafCoset c l i g := rfl

/-- Regard an edge coset as a literal edge of the coset graph. -/
def edgeOfCoset (e : EdgeCoset (MonoidHom.id (StarAmalgam c l))) : (cosetGraph c l).edgeSet :=
  ⟨s(edgeCenter c l e, edgeLeaf c l e), by
    apply ((cosetGraph c l).mem_edgeSet).mpr
    obtain ⟨i, a⟩ := e
    obtain ⟨g, rfl⟩ := Quotient.exists_rep a
    exact cosetGraph_adj c l i g⟩

@[simp] theorem edgeOfCoset_mk (i : ι) (g : StarAmalgam c l) :
    (edgeOfCoset c l (edgeCoset (MonoidHom.id _) i g)).val =
      s(centralCoset c l g, leafCoset c l i g) := rfl

/-- The edge set of the graph is exactly its set of edge cosets. -/
noncomputable def edgeCosetEquiv
    (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i)) :
    EdgeCoset (MonoidHom.id (StarAmalgam c l)) ≃ (cosetGraph c l).edgeSet :=
  Equiv.ofBijective (edgeOfCoset c l) ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    obtain ⟨g, rfl⟩ := Quotient.exists_rep a
    obtain ⟨h, rfl⟩ := Quotient.exists_rep b
    have he' : s(centralCoset c l g, leafCoset c l i g) = s(centralCoset c l h, leafCoset c l j h) :=
      congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨hC, hP⟩ | ⟨hC, _⟩
    · have hij : i = j := congrArg Sigma.fst (Sum.inr.inj hP)
      subst j
      exact (edgeCoset_eq_iff_same_endpoints c l hc hl i g h).mpr ⟨hC, hP⟩
    · simp [centralCoset, leafCoset] at hC,
    by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨i, g, hab | hba⟩ := ((cosetGraph c l).mem_edgeSet).mp he
        · rcases hab with ⟨rfl, rfl⟩
          exact ⟨edgeCoset (MonoidHom.id _) i g, rfl⟩
        · rcases hba with ⟨rfl, rfl⟩
          exact ⟨edgeCoset (MonoidHom.id _) i g, Subtype.ext Sym2.eq_swap⟩⟩

/-- Any two vertex-group steps give a graph walk between the two relevant
central cosets. -/
private theorem centralCoset_reachable_mul_center (g : StarAmalgam c l) (x : C) :
    (cosetGraph c l).Reachable (centralCoset c l g) (centralCoset c l (g * center c l x)) := by
  have he : centralCoset c l g = centralCoset c l (g * center c l x) :=
    (centralCoset_eq_iff c l _ _).mpr (by simp [← mul_assoc])
  exact he ▸ .rfl

private theorem centralCoset_reachable_mul_leaf (g : StarAmalgam c l) (i : ι) (x : P i) :
    (cosetGraph c l).Reachable (centralCoset c l g) (centralCoset c l (g * leaf c l i x)) := by
  have he : leafCoset c l i g = leafCoset c l i (g * leaf c l i x) :=
    (leafCoset_eq_iff c l i _ _).mpr (by simp [← mul_assoc])
  apply (cosetGraph_adj c l i g).reachable.trans
  rw [he]
  exact (cosetGraph_adj c l i (g * leaf c l i x)).symm.reachable

/-- The coset graph is connected, because the vertex groups generate the star. -/
theorem cosetGraph_connected : (cosetGraph c l).Connected := by
  let S : Subgroup (StarAmalgam c l) := {
    carrier := {x | ∀ g, (cosetGraph c l).Reachable
      (centralCoset c l g) (centralCoset c l (g * x))}
    one_mem' := by intro g; simp
    mul_mem' := by
      intro x y hx hy g
      exact (mul_assoc g x y) ▸ (hx g).trans (hy (g * x))
    inv_mem' := by
      intro x hx g
      exact (show (cosetGraph c l).Reachable (centralCoset c l (g * x⁻¹)) (centralCoset c l g)
        from by simpa [mul_assoc] using hx (g * x⁻¹)).symm }
  have he : S = ⊤ := by
    apply top_unique
    rw [← closure_vertices_eq_top (c := c) (l := l), Subgroup.closure_le]
    rintro _ (⟨x, rfl⟩ | he)
    · exact fun g => centralCoset_reachable_mul_center c l g x
    · obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp he
      exact fun g => centralCoset_reachable_mul_leaf c l g i x
  have reach (x : StarAmalgam c l) :
      (cosetGraph c l).Reachable (centralCoset c l 1) (centralCoset c l x) := by
    have hm : x ∈ S := he.symm ▸ (Subgroup.mem_top x)
    change ∀ g, _ at hm
    simpa using hm 1
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨centralCoset c l 1, ?_⟩
  intro b
  rcases b with b | ⟨i, b⟩
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep b
    exact reach g
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep b
    exact (reach g).trans (cosetGraph_adj c l i g).reachable

private abbrev identityQuotient : StarAmalgam c l →* StarAmalgam c l := MonoidHom.id _

private def groupPotential (g : StarAmalgam c l) :
    FreeGroup (EdgeCoset (identityQuotient c l)) :=
  (quotientTranslation (identityQuotient c l) g).label 1

private theorem groupPotential_mul_center (g : StarAmalgam c l) (x : C) :
    groupPotential c l (g * center c l x) = groupPotential c l g := by
  simp [groupPotential]

private theorem groupPotential_mul_leaf (g : StarAmalgam c l) (i : ι) (x : P i) :
    groupPotential c l (g * leaf c l i x) =
      groupPotential c l g * (FreeGroup.of (edgeCoset (identityQuotient c l) i g))⁻¹ *
        FreeGroup.of (edgeCoset (identityQuotient c l) i (g * leaf c l i x)) := by
  simp [groupPotential, Function.comp_def, mul_assoc]

/-- At a center vertex use the cocycle label itself. At a leaf vertex remove
the last edge label. Both values are independent of the coset representative. -/
private def vertexPotential :
    CosetVertex c l → FreeGroup (EdgeCoset (identityQuotient c l))
  | .inl a => Quotient.liftOn' a (groupPotential c l) (by
      intro g h he
      obtain ⟨x, hx⟩ := QuotientGroup.leftRel_apply.mp he
      have hh : h = g * center c l x := by rw [hx, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hh, groupPotential_mul_center])
  | .inr ⟨i, a⟩ => Quotient.liftOn' a
      (fun g => groupPotential c l g * (FreeGroup.of (edgeCoset (identityQuotient c l) i g))⁻¹)
      (by
        intro g h he
        obtain ⟨x, hx⟩ := QuotientGroup.leftRel_apply.mp he
        have hh : h = g * leaf c l i x := by rw [hx, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [hh, groupPotential_mul_leaf]
        simp [mul_assoc])

private theorem vertexPotential_edge (i : ι) (g : StarAmalgam c l) :
    vertexPotential c l (centralCoset c l g) =
      vertexPotential c l (leafCoset c l i g) *
        FreeGroup.of (edgeCoset (identityQuotient c l) i g) := by
  change groupPotential c l g = groupPotential c l g *
    (FreeGroup.of (edgeCoset (identityQuotient c l) i g))⁻¹ * _
  simp [mul_assoc]

private noncomputable def edgeCharacter
    (e : EdgeCoset (identityQuotient c l)) : FreeGroup (EdgeCoset (identityQuotient c l)) →* Multiplicative ℤ := by
  classical
  exact FreeGroup.lift fun e' => Multiplicative.ofAdd (if e' = e then 1 else 0)

open Classical in
private theorem edgeCharacter_of (e e' : EdgeCoset (identityQuotient c l)) :
    edgeCharacter c l e (FreeGroup.of e') =
      if e' = e then Multiplicative.ofAdd (1 : ℤ) else 1 := by
  classical
  by_cases h : e' = e <;> simp [edgeCharacter, h]

/-- The selected edge is a bridge. Evaluating its character on the vertex
potential is constant on every walk that avoids the edge. -/
private theorem cosetGraph_bridge (i : ι) (g : StarAmalgam c l) :
    (cosetGraph c l).IsBridge s(centralCoset c l g, leafCoset c l i g) := by
  classical
  rw [SimpleGraph.isBridge_iff]
  intro h
  let e := edgeCoset (identityQuotient c l) i g
  let χ := edgeCharacter c l e
  let value := χ ∘ vertexPotential c l
  have nontrivial : value (centralCoset c l g) ≠ value (leafCoset c l i g) := by
    change χ (vertexPotential c l (centralCoset c l g)) ≠ χ (vertexPotential c l (leafCoset c l i g))
    rw [vertexPotential_edge c l i g, map_mul, edgeCharacter_of]
    simp [e]
  apply nontrivial
  have across (a b : CosetVertex c l)
      (hab : ((cosetGraph c l).deleteEdges {s(centralCoset c l g, leafCoset c l i g)}).Adj a b) :
      value a = value b := by
    have he : s(a, b) ≠ s(centralCoset c l g, leafCoset c l i g) := by
      simpa only [Set.mem_singleton_iff] using (SimpleGraph.deleteEdges_adj.mp hab).2
    have eNe (j : ι) (k : StarAmalgam c l)
        (hAB : s(a, b) = s(centralCoset c l k, leafCoset c l j k)) :
        edgeCoset (identityQuotient c l) j k ≠ e := by
      intro hEq
      apply he
      have he' : s(centralCoset c l k, leafCoset c l j k) =
          s(centralCoset c l g, leafCoset c l i g) := by
        simpa only [e, edgeOfCoset_mk] using congrArg (fun edge => (edgeOfCoset c l edge).val) hEq
      exact hAB.trans he'
    have eqOfOther (j : ι) (k : StarAmalgam c l)
        (hneq : edgeCoset (identityQuotient c l) j k ≠ e) :
        value (centralCoset c l k) = value (leafCoset c l j k) := by
      change χ (vertexPotential c l (centralCoset c l k)) = χ (vertexPotential c l (leafCoset c l j k))
      rw [vertexPotential_edge c l j k, map_mul, edgeCharacter_of, ite_eq_right hneq, mul_one]
    obtain ⟨j, k, hk | hk⟩ := (SimpleGraph.deleteEdges_adj.mp hab).1
    · rcases hk with ⟨rfl, rfl⟩
      exact eqOfOther j k (eNe j k rfl)
    · rcases hk with ⟨rfl, rfl⟩
      exact (eqOfOther j k (eNe j k (Sym2.eq_swap))).symm
  have eqOfWalk {a b : CosetVertex c l}
      (w : ((cosetGraph c l).deleteEdges {s(centralCoset c l g, leafCoset c l i g)}).Walk a b) :
      value a = value b := by
    induction w with
    | nil => rfl
    | cons hStep _ ih => exact (across _ _ hStep).trans ih
  exact h.elim eqOfWalk

/-- Each edge is a bridge, so the coset graph is acyclic. -/
theorem cosetGraph_acyclic : (cosetGraph c l).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  obtain ⟨i, g, h | h⟩ := huv
  · rcases h with ⟨rfl, rfl⟩
    exact cosetGraph_bridge c l i g
  · rcases h with ⟨rfl, rfl⟩
    rw [Sym2.eq_swap]
    exact cosetGraph_bridge c l i g

/-- The coset graph of the star amalgam is a tree. -/
theorem cosetGraph_isTree : (cosetGraph c l).IsTree :=
  ⟨cosetGraph_connected c l, cosetGraph_acyclic c l⟩

end RamseyGroups.Transfer.StarAmalgam
