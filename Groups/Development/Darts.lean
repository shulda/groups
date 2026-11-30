module

public import Groups.Development.Incidence
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace RamseyGroups

universe u v w

/-- A dart records an edge together with its orientation. -/
inductive DiagramDart (X : Type u)
  | forward (edge : DiagramEdge X)
  | backward (edge : DiagramEdge X)

namespace DiagramDart

variable {X : Type u}

def reverse : DiagramDart X → DiagramDart X
  | .forward e => .backward e
  | .backward e => .forward e

def source : DiagramDart X → Nat
  | .forward e => e.source
  | .backward e => e.target

def target : DiagramDart X → Nat
  | .forward e => e.target
  | .backward e => e.source

theorem reverse_involutive : Function.Involutive (reverse : DiagramDart X → DiagramDart X) :=
  fun d => by cases d <;> rfl

theorem reverse_ne (d : DiagramDart X) : d.reverse ≠ d := by cases d <;> simp [reverse]

def reversal : Equiv.Perm (DiagramDart X) := reverse_involutive.toPerm _

/-- The oriented dart list traverses from one endpoint to the other. -/
def Walk : Nat → Nat → List (DiagramDart X) → Prop
  | start, finish, [] => start = finish
  | start, finish, d :: ds => d.source = start ∧ Walk d.target finish ds

theorem Walk.append {x y z : Nat} {left right : List (DiagramDart X)}
    (hl : Walk x y left) (hr : Walk y z right) : Walk x z (left ++ right) := by
  induction left generalizing x with
  | nil => exact (show x = y from hl).symm ▸ hr
  | cons d left ih => exact ⟨hl.1, ih hl.2⟩

private theorem walk_first {start finish : Nat} {l : List (DiagramDart X)}
    (h : Walk start finish l) (nonempty : 0 < l.length) : l[0].source = start := by
  cases l with
  | nil => simp at nonempty
  | cons d l => exact h.1

private theorem walk_next {start finish : Nat} {l : List (DiagramDart X)}
    (h : Walk start finish l) (i : Nat) (hi : i + 1 < l.length) :
    l[i].target = l[i + 1].source := by
  induction l generalizing start i with
  | nil => simp at hi
  | cons d l ih =>
    cases i with
    | zero => exact (walk_first h.2 (by simpa using hi)).symm
    | succ i => exact ih h.2 i (by simpa using hi)

private theorem walk_last {start finish : Nat} {l : List (DiagramDart X)}
    (h : Walk start finish l) (i : Nat) (hi : i + 1 = l.length) :
    (l[i]'(by omega)).target = finish := by
  induction l generalizing start i with
  | nil => simp at hi
  | cons d l ih =>
    cases i with
    | zero =>
      have empty : l = [] := List.length_eq_zero_iff.mp (by simpa using hi)
      subst l
      exact h.2
    | succ i => exact ih h.2 i (by simpa using hi)

/-- Rotation along a simple oriented face passes to the next incident dart. -/
theorem Walk.successor_source [DecidableEq (DiagramDart X)] {start : Nat}
    {l : List (DiagramDart X)} (h : Walk start start l) (hn : l.Nodup) {d : DiagramDart X}
    (hd : d ∈ l) : (l.formPerm d).source = d.target := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [List.formPerm_apply_getElem _ hn]
  by_cases hnext : i + 1 < l.length
  · have eq := Nat.mod_eq_of_lt hnext
    simp only [eq]
    exact (walk_next h i hnext).symm
  · have hend : i + 1 = l.length := by omega
    simp only [hend, Nat.mod_self]
    exact (walk_first h (by omega)).trans (walk_last h i hend).symm

end DiagramDart

theorem DiagramPath.darts_walk {X : Type u} {a b : Nat} {word : List X}
    (p : DiagramPath X a b word) :
    DiagramDart.Walk a b (p.edges.map DiagramDart.forward) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    exact ⟨rfl, ih⟩

namespace MultiplicationTables

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}

namespace DiagramTriangle

/-- The oriented face boundary in cyclic order. -/
def darts (f : T.DiagramTriangle) : List (DiagramDart X) :=
  if f.expansion then [.forward f.diagonal, .backward f.right, .backward f.left]
  else [.forward f.left, .forward f.right, .backward f.diagonal]

theorem darts_perm (f : T.DiagramTriangle) :
    f.darts.Perm (f.forward.map DiagramDart.forward ++ f.backward.map DiagramDart.backward) := by
  cases h : f.expansion
  · simp [darts, forward, backward, h]
  · simpa [darts, forward, backward, h] using
      (List.Perm.swap (DiagramDart.backward f.left) (.backward f.right) []).cons (.forward f.diagonal)

theorem darts_walk (f : T.DiagramTriangle) :
    DiagramDart.Walk f.left.source f.left.source f.darts := by
  cases h : f.expansion <;>
    simp [darts, h, DiagramDart.Walk, DiagramDart.source, DiagramDart.target,
      f.joins, f.sameSource, f.sameTarget]

end DiagramTriangle

namespace ShellingIncidence

variable {top : X} {path : List X}

/-- Cap the boundary by the outside face, traversing the lower path forward
and the top edge backward. -/
def outsideDarts (D : T.ShellingIncidence top path) : List (DiagramDart X) :=
  D.lower.edges.map DiagramDart.forward ++ [DiagramDart.backward D.topEdge]

def faceDarts (D : T.ShellingIncidence top path) : List (List (DiagramDart X)) :=
  D.faces.map DiagramTriangle.darts ++ [D.outsideDarts]

open scoped List in
private theorem perm_append_middle {α : Type*} (a b c d : List α) :
    a ++ b ++ (c ++ d) ~ a ++ c ++ (b ++ d) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a

open scoped List in
private theorem separate_face_darts (faces : List T.DiagramTriangle) :
    faces.flatMap DiagramTriangle.darts ~
      (faces.flatMap DiagramTriangle.forward).map DiagramDart.forward ++
      (faces.flatMap DiagramTriangle.backward).map DiagramDart.backward := by
  induction faces with
  | nil => exact .refl []
  | cons f faces ih =>
    simp only [List.flatMap_cons, List.map_append]
    exact (f.darts_perm.append ih).trans (perm_append_middle _ _ _ _)

/-- The face boundaries partition all oriented edges of the diagram. -/
theorem face_darts_perm (D : T.ShellingIncidence top path) :
    D.faceDarts.flatten.Perm
      (D.edges.map DiagramDart.forward ++ D.edges.map DiagramDart.backward) := by
  simp only [faceDarts, outsideDarts, List.flatten_append, ← List.flatMap_def, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  have h := (separate_face_darts D.faces).append_right
    (D.lower.edges.map DiagramDart.forward ++ [DiagramDart.backward D.topEdge])
  refine h.trans ((perm_append_middle _ _ _ _).trans ?_)
  simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc] using
    (D.forwardIncidence.map DiagramDart.forward).append
      (D.backwardIncidence.map DiagramDart.backward)

theorem face_darts_nodup (D : T.ShellingIncidence top path) :
    D.faceDarts.flatten.Nodup := by
  have hedge : D.edges.Nodup := List.Nodup.of_map _ D.idsDistinct
  rw [D.face_darts_perm.nodup_iff, List.nodup_append]
  exact ⟨hedge.map (fun _ _ h => DiagramDart.forward.inj h),
    hedge.map (fun _ _ h => DiagramDart.backward.inj h),
    fun x hx y hy => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
      simp⟩

/-- The darts of the concrete capped diagram. -/
abbrev Dart (D : T.ShellingIncidence top path) :=
  {d : DiagramDart X // d ∈ D.faceDarts.flatten}

noncomputable instance (D : T.ShellingIncidence top path) : Fintype D.Dart := by
  classical
  exact Fintype.ofFinset D.faceDarts.flatten.toFinset (fun _ => List.mem_toFinset)

theorem reverse_mem (D : T.ShellingIncidence top path)
    {d : DiagramDart X} (hd : d ∈ D.faceDarts.flatten) :
    d.reverse ∈ D.faceDarts.flatten := by
  apply D.face_darts_perm.mem_iff.mpr
  have hm := D.face_darts_perm.mem_iff.mp hd
  cases d <;> simpa [DiagramDart.reverse, List.mem_append, List.mem_map] using hm

/-- The involution which reverses each edge of the capped diagram. -/
def edgeFlip (D : T.ShellingIncidence top path) : Equiv.Perm D.Dart where
  toFun := fun d => ⟨d.val.reverse, D.reverse_mem d.prop⟩
  invFun := fun d => ⟨d.val.reverse, D.reverse_mem d.prop⟩
  left_inv := fun d => Subtype.ext (DiagramDart.reverse_involutive d.val)
  right_inv := fun d => Subtype.ext (DiagramDart.reverse_involutive d.val)

theorem edgeFlip_ne (D : T.ShellingIncidence top path) (d : D.Dart) :
    D.edgeFlip d ≠ d := fun h => d.val.reverse_ne (congrArg Subtype.val h)

def cycleFaces {α : Type*} [DecidableEq α] (ls : List (List α)) : Equiv.Perm α :=
  (ls.map List.formPerm).prod

theorem cycleFaces_fixed {α : Type*} [DecidableEq α] {ls : List (List α)} {a : α}
    (h : a ∉ ls.flatten) : cycleFaces ls a = a := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hh : a ∉ l ∧ a ∉ ls.flatten := by
      simpa only [List.flatten_cons, List.mem_append, not_or] using h
    change l.formPerm (cycleFaces ls a) = a
    rw [ih hh.2, List.formPerm_apply_of_notMem hh.1]

theorem cycleFaces_agrees {α : Type*} [DecidableEq α] {ls : List (List α)}
    (hn : ls.flatten.Nodup) {l : List α} (hl : l ∈ ls) {a : α} (ha : a ∈ l) :
    cycleFaces ls a = l.formPerm a := by
  induction ls with
  | nil => simp at hl
  | cons f ls ih =>
    change f.formPerm (cycleFaces ls a) = l.formPerm a
    have hsplit := List.nodup_append.mp (show (f ++ ls.flatten).Nodup from hn)
    rcases List.mem_cons.mp hl with rfl | hl
    · have hnot : a ∉ ls.flatten := fun hm => hsplit.2.2 a ha a hm rfl
      rw [cycleFaces_fixed hnot]
    · have hlm : l.formPerm a ∈ ls.flatten :=
        List.mem_flatten_of_mem hl (List.formPerm_apply_mem_of_mem ha)
      have hf : l.formPerm a ∉ f := fun hm => hsplit.2.2 _ hm _ hlm rfl
      rw [ih hsplit.2.1 hl, List.formPerm_apply_of_notMem hf]

theorem cycleFaces_preserves_mem {α : Type*} [DecidableEq α] {ls : List (List α)}
    (hn : ls.flatten.Nodup) (a : α) : cycleFaces ls a ∈ ls.flatten ↔ a ∈ ls.flatten := by
  by_cases ha : a ∈ ls.flatten
  · obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
    rw [cycleFaces_agrees hn hl hal]
    exact iff_of_true (List.mem_flatten_of_mem hl (List.formPerm_apply_mem_of_mem hal)) ha
  · rw [cycleFaces_fixed ha]

theorem face_nodup_of_flatten_nodup {α : Type*} {ls : List (List α)}
    (hn : ls.flatten.Nodup) {l : List α} (hl : l ∈ ls) : l.Nodup := by
  induction ls with
  | nil => simp at hl
  | cons f ls ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hn.of_append_left
    · exact ih hn.of_append_right hl

/-- Distinct marked faces are exactly the cyclic orbits of the face successor. -/
theorem cycleFaces_cycle_on {α : Type*} [DecidableEq α] {ls : List (List α)}
    (hn : ls.flatten.Nodup) {l : List α} (hl : l ∈ ls) :
    (cycleFaces ls).IsCycleOn {a | a ∈ l} := by
  have localCycle := (face_nodup_of_flatten_nodup hn hl).isCycleOn_formPerm
  have agree {a : α} (ha : a ∈ l) : cycleFaces ls a = l.formPerm a :=
    cycleFaces_agrees hn hl ha
  have hpow (n : Nat) (a : α) (ha : a ∈ l) :
      ((cycleFaces ls) ^ n) a = (l.formPerm ^ n) a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      exact agree (localCycle.1.mapsTo.perm_pow _ ha)
  have preserving (a : α) : cycleFaces ls a ∈ l ↔ a ∈ l := by
    constructor
    · intro ha
      obtain ⟨b, hb, heq⟩ := localCycle.1.surjOn (show cycleFaces ls a ∈ {x | x ∈ l} from ha)
      have eq := (cycleFaces ls).injective ((agree hb).trans heq)
      exact eq ▸ hb
    · intro ha
      rw [agree ha]
      exact List.formPerm_apply_mem_of_mem ha
  refine ⟨(cycleFaces ls).bijOn preserving, ?_⟩
  intro a ha b hb
  obtain ⟨n, heq⟩ := localCycle.exists_pow_eq' l.finite_toSet ha hb
  exact ⟨(n : Int), by simpa [hpow n a ha] using heq⟩


/-- Rotate each face cycle, including the boundary face, by one dart. -/
noncomputable def faceSuccessor (D : T.ShellingIncidence top path) : Equiv.Perm D.Dart := by
  classical
  exact (cycleFaces D.faceDarts).subtypePerm (cycleFaces_preserves_mem D.face_darts_nodup)

/-- The face successor restricts on each marked face to the cycle of its
own oriented boundary. -/
theorem faceSuccessor_agrees (D : T.ShellingIncidence top path)
    {l : List (DiagramDart X)} (hl : l ∈ D.faceDarts) (d : D.Dart) (hd : d.val ∈ l) :
    (D.faceSuccessor d).val = (@List.formPerm _ (Classical.decEq _) l d.val) := by
  classical
  change cycleFaces D.faceDarts d.val = l.formPerm d.val
  exact cycleFaces_agrees D.face_darts_nodup hl hd

theorem outside_darts_walk (D : T.ShellingIncidence top path) :
    DiagramDart.Walk 0 0 D.outsideDarts := by
  apply D.lower.darts_walk.append
  exact ⟨D.topEndpts.2.1, D.topEndpts.1⟩

theorem faceSuccessor_source (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.faceSuccessor d).val.source = d.val.target := by
  classical
  obtain ⟨l, hl, hld⟩ := List.mem_flatten.mp d.prop
  have hn : l.Nodup := face_nodup_of_flatten_nodup D.face_darts_nodup hl
  have walk : ∃ start, DiagramDart.Walk start start l := by
    have hface : l ∈ D.faces.map DiagramTriangle.darts ∨ l = D.outsideDarts := by
      simpa [faceDarts] using hl
    rcases hface with hface | rfl
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hface
      exact ⟨f.left.source, f.darts_walk⟩
    · exact ⟨0, D.outside_darts_walk⟩
  obtain ⟨start, walk⟩ := walk
  rw [D.faceSuccessor_agrees hl d hld]
  exact walk.successor_source hn hld

theorem faceSuccessor_sameCycle_iff (D : T.ShellingIncidence top path) (d e : D.Dart) :
    D.faceSuccessor.SameCycle d e ↔
      ∃ l ∈ D.faceDarts, d.val ∈ l ∧ e.val ∈ l := by
  classical
  change ((cycleFaces D.faceDarts).subtypePerm _).SameCycle d e ↔ _
  rw [Equiv.Perm.sameCycle_subtypePerm]
  constructor
  · intro h
    obtain ⟨l, hl, hld⟩ := List.mem_flatten.mp d.prop
    obtain ⟨z, heq⟩ := h
    have chain := cycleFaces_cycle_on D.face_darts_nodup hl
    have hle : e.val ∈ {a | a ∈ l} := heq ▸ (chain.1.perm_zpow z).mapsTo hld
    exact ⟨l, hl, hld, hle⟩
  · rintro ⟨l, hl, hld, hle⟩
    exact (cycleFaces_cycle_on D.face_darts_nodup hl).2 hld hle


/-- The rotation around vertices is the face successor after reversing the
current dart. -/
noncomputable def vertexRotation (D : T.ShellingIncidence top path) : Equiv.Perm D.Dart :=
  D.faceSuccessor * D.edgeFlip

theorem vertexRotation_preserves_source (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.vertexRotation d).val.source = d.val.source := by
  change (D.faceSuccessor (D.edgeFlip d)).val.source = d.val.source
  rw [D.faceSuccessor_source]
  change d.val.reverse.target = d.val.source
  cases d.val <;> rfl

end ShellingIncidence
end MultiplicationTables
end RamseyGroups
