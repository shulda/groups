module

public import Groups.Transfer.CosetTreeMap

@[expose] public section

/-! Choose group representatives in order along a walk in a star's coset tree. -/

namespace RamseyGroups.Transfer.StarAmalgam

open Monoid

universe u v w

variable {ι : Type v} {C : Type u} {P E : ι → Type u}
  [Group C] [∀ i, Group (P i)] [∀ i, Group (E i)]
  {c : ∀ i, E i →* C} {l : ∀ i, E i →* P i}

/-- A group element represents a vertex if it belongs to its coset. -/
def Represents (v : CosetVertex c l) (g : StarAmalgam c l) : Prop :=
  match v with
  | .inl a => a = (g : StarAmalgam c l ⧸ (center c l).range)
  | .inr ⟨i, a⟩ => a = (g : StarAmalgam c l ⧸ (leaf c l i).range)

@[simp] theorem represents_central (g h : StarAmalgam c l) :
    Represents (centralCoset c l g) h ↔ g⁻¹ * h ∈ (center c l).range :=
  QuotientGroup.eq

@[simp] theorem represents_leaf (i : ι) (g h : StarAmalgam c l) :
    Represents (leafCoset c l i g) h ↔ g⁻¹ * h ∈ (leaf c l i).range :=
  QuotientGroup.eq

/-- The vertex group associated with a coset vertex. -/
def vertexGroup : CosetVertex c l → Subgroup (StarAmalgam c l)
  | .inl _ => (center c l).range
  | .inr ⟨i, _⟩ => (leaf c l i).range

theorem inv_mul_mem_vertexGroup {v : CosetVertex c l} {a b : StarAmalgam c l}
    (ha : Represents v a) (hb : Represents v b) : a⁻¹ * b ∈ vertexGroup v := by
  rcases v with v | ⟨i, v⟩
  · exact QuotientGroup.eq.mp (ha.symm.trans hb)
  · exact QuotientGroup.eq.mp (ha.symm.trans hb)

/-- A representative of a literal edge has the two endpoint cosets as its
central coset and its leaf coset of the indicated type. -/
def RepresentsEdge (e : Sym2 (CosetVertex c l)) (g : StarAmalgam c l) : Prop :=
  ∃ i, e = s(centralCoset c l g, leafCoset c l i g)

/-- Vertices of an adjacent pair have a simultaneous representative. -/
theorem exists_represents_adj {a b : CosetVertex c l} (h : (cosetGraph c l).Adj a b) :
    ∃ g, Represents a g ∧ Represents b g ∧ RepresentsEdge s(a, b) g := by
  obtain ⟨i, g, h | h⟩ := h
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨g, rfl, rfl, i, rfl⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨g, rfl, rfl, i, Sym2.eq_swap⟩

/-- One step at a coset vertex, with group representatives for entry and exit.
A missing port marks one of the endpoints of the walk. -/
structure CosetVisit (c : ∀ i, E i →* C) (l : ∀ i, E i →* P i) where
  vertex : CosetVertex c l
  enter : StarAmalgam c l
  leave : StarAmalgam c l
  incoming : Option (Sym2 (CosetVertex c l))
  outgoing : Option (Sym2 (CosetVertex c l))
  enter_rep : Represents vertex enter
  leave_rep : Represents vertex leave
  incoming_rep : ∀ e ∈ incoming, RepresentsEdge e enter
  outgoing_rep : ∀ e ∈ outgoing, RepresentsEdge e leave
  incoming_inc : ∀ e ∈ incoming, vertex ∈ e
  outgoing_inc : ∀ e ∈ outgoing, vertex ∈ e

namespace CosetVisit

/-- The group element traversed in the vertex group during this visit. -/
def increment (v : CosetVisit c l) : StarAmalgam c l := v.enter⁻¹ * v.leave

theorem increment_mem (v : CosetVisit c l) : v.increment ∈ vertexGroup v.vertex :=
  inv_mul_mem_vertexGroup v.enter_rep v.leave_rep

private theorem telescopes {D : Type w} [Group D] (f : StarAmalgam c l →* D)
    (a b k : StarAmalgam c l) :
    f (a⁻¹ * k) * f (k⁻¹ * b) = f (a⁻¹ * b) := by
  rw [← map_mul]
  simp [mul_assoc]

end CosetVisit

private theorem exists_cosetVisits_aux {a b : CosetVertex c l} (p : (cosetGraph c l).Walk a b)
    (g h : StarAmalgam c l) (hg : Represents a g) (hh : Represents b h)
    (incoming : Option (Sym2 (CosetVertex c l))) (hin : ∀ e ∈ incoming, RepresentsEdge e g)
    (hinInc : ∀ e ∈ incoming, a ∈ e) :
    ∃ visits : List (CosetVisit c l),
      visits.map CosetVisit.vertex = p.support ∧
      (∀ v ∈ visits.head?, v.enter = g ∧ v.incoming = incoming) ∧
      (∀ v ∈ visits.getLast?, v.leave = h ∧ v.outgoing = none) ∧
      visits.IsChain (fun v₁ v₂ => v₁.leave = v₂.enter ∧ v₁.outgoing = v₂.incoming) ∧
      (∀ v ∈ visits, v.incoming = none → v.vertex = a ∧ v.enter = g ∧ incoming = none) ∧
      (∀ v ∈ visits, v.outgoing = none → v.vertex = b ∧ v.leave = h) ∧
      ∀ {D : Type w} [Group D] (f : StarAmalgam c l →* D),
        (visits.map fun v => f v.increment).prod = f (g⁻¹ * h) := by
  induction p generalizing g incoming with
  | nil =>
    let visit : CosetVisit c l :=
      ⟨_, g, h, incoming, none, hg, hh, hin, by simp, hinInc, by simp⟩
    refine ⟨[visit], rfl, ?_, ?_, .singleton _, ?_, ?_, ?_⟩
    · simp [visit]
    · simp [visit]
    · simp [visit]
    · simp [visit]
    · intro D inst f
      simp [visit, CosetVisit.increment]
  | @cons a b z hab p ih =>
    obtain ⟨k, hkA, hkB, hk⟩ := exists_represents_adj hab
    obtain ⟨vs, hp, hd, hl, hchain, hfirst, hlast, ht⟩ :=
      ih k hkB hh (some s(a, b)) (by simpa using hk) (by simp [Sym2.mem_iff])
    let visit : CosetVisit c l :=
      ⟨a, g, k, incoming, some s(a, b), hg, hkA, hin, by simpa using hk,
        hinInc, by simp [Sym2.mem_iff]⟩
    have hv : vs ≠ [] := by
      intro he
      simp [he] at hp
    refine ⟨visit :: vs, ?_, ?_, ?_, hchain.cons ?_, ?_, ?_, ?_⟩
    · simp [visit, hp]
    · simp [visit]
    · simpa only [List.getLast?_cons_of_ne_nil hv] using hl
    · intro v hv
      exact ⟨(hd v hv).1.symm, (hd v hv).2.symm⟩
    · intro v hv hnone
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨rfl, rfl, hnone⟩
      · exact (Option.some_ne_none _ (hfirst v hv hnone).2.2).elim
    · intro v hv hnone
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (Option.some_ne_none _ hnone).elim
      · exact hlast v hv hnone
    · intro D inst f
      rw [List.map_cons, List.prod_cons, ht f]
      exact CosetVisit.telescopes f g h k

/-- Every coset-tree walk admits vertex-group increments which telescope from
a chosen initial representative to a chosen final representative. One
entry per support vertex makes visits along a path pairwise distinct. -/
theorem exists_cosetVisits {a b : CosetVertex c l} (p : (cosetGraph c l).Walk a b)
    (g h : StarAmalgam c l) (hg : Represents a g) (hh : Represents b h) :
    ∃ visits : List (CosetVisit c l),
      visits.map CosetVisit.vertex = p.support ∧
      (∀ v ∈ visits.head?, v.enter = g ∧ v.incoming = none) ∧
      (∀ v ∈ visits.getLast?, v.leave = h ∧ v.outgoing = none) ∧
      visits.IsChain (fun v₁ v₂ => v₁.leave = v₂.enter ∧ v₁.outgoing = v₂.incoming) ∧
      (∀ v ∈ visits, v.incoming = none → v.vertex = a ∧ v.enter = g) ∧
      (∀ v ∈ visits, v.outgoing = none → v.vertex = b ∧ v.leave = h) ∧
      ∀ {D : Type w} [Group D] (f : StarAmalgam c l →* D),
        (visits.map fun v => f v.increment).prod = f (g⁻¹ * h) := by
  obtain ⟨vs, hs, hd, hl, hc, hi, ho, ht⟩ := exists_cosetVisits_aux p g h hg hh none (by simp) (by simp)
  exact ⟨vs, hs, hd, hl, hc, fun v hv hnone =>
    ⟨(hi v hv hnone).1, (hi v hv hnone).2.1⟩, ho, ht⟩

end RamseyGroups.Transfer.StarAmalgam
