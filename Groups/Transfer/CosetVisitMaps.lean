module

public import Groups.Transfer.CosetVisits
public import Groups.Transfer.ProfileStarCoset

@[expose] public section

/-! Mapping paths with their representatives into the full star. -/

namespace RamseyGroups.Transfer.StarAmalgam

open Monoid

universe u v

section Translation

variable {ι : Type v} {C : Type u} {P E : ι → Type u}
  [Group C] [∀ i, Group (P i)] [∀ i, Group (E i)]
  {c : ∀ i, E i →* C} {l : ∀ i, E i →* P i}

def translateQuotient {H : Type*} [Group H] {A : Subgroup H} (g : H) :
    (H ⧸ A) → (H ⧸ A) :=
  Quotient.map' (g * ·) (by intro a b hab; simpa [QuotientGroup.leftRel_apply, ← mul_assoc] using hab)

private theorem translateQuotient_injective {H : Type*} [Group H] {A : Subgroup H} (g : H) :
    Function.Injective (translateQuotient (A := A) g) := by
  intro x y heq
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  have heq' : ((g * a : H) : H ⧸ A) = ((g * b : H) : H ⧸ A) := heq
  apply QuotientGroup.eq.mpr
  simpa [← mul_assoc] using QuotientGroup.eq.mp heq'

/-- Left multiplication induces a map on the coset vertices. -/
def translateVertex (g : StarAmalgam c l) : CosetVertex c l → CosetVertex c l
  | .inl a => .inl (translateQuotient g a)
  | .inr ⟨i, a⟩ => .inr ⟨i, translateQuotient g a⟩

@[simp] theorem translateVertex_center (a b : StarAmalgam c l) :
    translateVertex a (centralCoset c l b) = centralCoset c l (a * b) := rfl

@[simp] theorem translateVertex_leaf (i : ι) (a b : StarAmalgam c l) :
    translateVertex a (leafCoset c l i b) = leafCoset c l i (a * b) := rfl

theorem translateVertex_injective (g : StarAmalgam c l) : Function.Injective (translateVertex g) := by
  intro a b heq
  rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
  · exact congrArg Sum.inl (translateQuotient_injective g (Sum.inl.inj heq))
  · change Sum.inl _ = Sum.inr _ at heq
    cases heq
  · change Sum.inr _ = Sum.inl _ at heq
    cases heq
  · have he := Sum.inr.inj heq
    have hij : i = j := congrArg Sigma.fst he
    subst j
    have hcoset := eq_of_heq (Sigma.mk.inj he).2
    exact congrArg (fun z => Sum.inr (⟨i, z⟩ : Σ j, StarAmalgam c l ⧸ (leaf c l j).range))
      (translateQuotient_injective g hcoset)

end Translation

section VisitMap

variable {ι : Type v} {C C' : Type u} {P E P' E' : ι → Type u}
  [Group C] [Group C'] [∀ i, Group (P i)] [∀ i, Group (E i)]
  [∀ i, Group (P' i)] [∀ i, Group (E' i)]
variable {c : ∀ i, E i →* C} {l : ∀ i, E i →* P i}
variable {c' : ∀ i, E' i →* C'} {l' : ∀ i, E' i →* P' i}
variable (F : CosetVertex c l → CosetVertex c' l')
variable (f : StarAmalgam c l → StarAmalgam c' l')
variable (hC : ∀ g, F (centralCoset c l g) = centralCoset c' l' (f g))
variable (hL : ∀ i g, F (leafCoset c l i g) = leafCoset c' l' i (f g))

include hC hL in
theorem represents_map {v : CosetVertex c l} {g : StarAmalgam c l} (h : Represents v g) :
    Represents (F v) (f g) := by
  rcases v with v | ⟨i, v⟩
  · have heq : v = (g : StarAmalgam c l ⧸ (center c l).range) := h
    change Represents (F (Sum.inl v)) (f g)
    rw [heq]
    change Represents (F (centralCoset c l g)) (f g)
    rw [hC]
    rfl
  · have heq : v = (g : StarAmalgam c l ⧸ (leaf c l i).range) := h
    change Represents (F (Sum.inr ⟨i, v⟩)) (f g)
    rw [heq]
    change Represents (F (leafCoset c l i g)) (f g)
    rw [hL]
    rfl

include hC hL in
theorem representsEdge_map {e : Sym2 (CosetVertex c l)} {g : StarAmalgam c l}
    (h : RepresentsEdge e g) :
    RepresentsEdge (Sym2.map F e) (f g) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, by simp [hC, hL]⟩

namespace CosetVisit

/-- Apply an endpoint-compatible vertex and element map to a visit. -/
def map (v : CosetVisit c l) : CosetVisit c' l' where
  vertex := F v.vertex
  enter := f v.enter
  leave := f v.leave
  incoming := v.incoming.map (Sym2.map F)
  outgoing := v.outgoing.map (Sym2.map F)
  enter_rep := represents_map F f hC hL v.enter_rep
  leave_rep := represents_map F f hC hL v.leave_rep
  incoming_rep := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Option.mem_map.mp he
    exact representsEdge_map F f hC hL (v.incoming_rep e' he')
  outgoing_rep := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Option.mem_map.mp he
    exact representsEdge_map F f hC hL (v.outgoing_rep e' he')
  incoming_inc := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Option.mem_map.mp he
    exact Sym2.mem_map.mpr ⟨v.vertex, v.incoming_inc e' he', rfl⟩
  outgoing_inc := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Option.mem_map.mp he
    exact Sym2.mem_map.mpr ⟨v.vertex, v.outgoing_inc e' he', rfl⟩

end CosetVisit
end VisitMap

end RamseyGroups.Transfer.StarAmalgam
