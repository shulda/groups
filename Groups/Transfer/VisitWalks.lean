module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Walks through labelled transitions

Parallel transitions and loops are allowed. A closed walk can be checked by
checking closed walks without repeated transition IDs. Repeating an ID with
the same orientation splits off a smaller closed walk. Repeating it with the
opposite orientation removes a conjugate of a smaller closed walk.
-/

namespace RamseyGroups
namespace Transfer

variable {X E D : Type*} [Group D]

structure VisitGraph (X E : Type*) where
  src : E → X
  dst : E → X

namespace VisitGraph

variable (Γ : VisitGraph X E)

abbrev Traversal (E : Type*) := E × Bool

def start (e : Traversal E) : X := if e.2 then Γ.dst e.1 else Γ.src e.1

def finish (e : Traversal E) : X := if e.2 then Γ.src e.1 else Γ.dst e.1

def flip (e : Traversal E) : Traversal E := (e.1, !e.2)

@[simp]
theorem start_flip (e : Traversal E) : Γ.start (flip e) = Γ.finish e := by
  rcases e with ⟨e, b⟩
  cases b <;> rfl

@[simp]
theorem finish_flip (e : Traversal E) : Γ.finish (flip e) = Γ.start e := by
  rcases e with ⟨e, b⟩
  cases b <;> rfl

def directedValue (label : E → D) (e : Traversal E) : D :=
  if e.2 then (label e.1)⁻¹ else label e.1

@[simp]
theorem directedValue_flip (label : E → D) (e : Traversal E) :
    directedValue label (flip e) = (directedValue label e)⁻¹ := by
  rcases e with ⟨e, b⟩
  cases b <;> simp [directedValue, flip]

def walkValue (label : E → D) (walk : List (Traversal E)) : D :=
  (walk.map (directedValue label)).prod

@[simp]
theorem walkValue_append (label : E → D) (a b : List (Traversal E)) :
    walkValue label (a ++ b) = walkValue label a * walkValue label b := by
  simp [walkValue, List.prod_append]

inductive IsWalk : X → List (Traversal E) → X → Prop
  | nil (x : X) : IsWalk x [] x
  | cons {x y : X} {w : List (Traversal E)} (d : Traversal E)
      (hs : Γ.start d = x) (tail : IsWalk (Γ.finish d) w y) : IsWalk x (d :: w) y

variable {Γ}

theorem cons_iff {x y : X} {d : Traversal E} {w : List (Traversal E)} :
    Γ.IsWalk x (d :: w) y ↔ Γ.start d = x ∧ Γ.IsWalk (Γ.finish d) w y := by
  constructor
  · intro h
    cases h with | cons _ heq tail => exact ⟨heq, tail⟩
  · rintro ⟨hs, tail⟩
    exact .cons d hs tail

theorem append_iff {x y : X} {a b : List (Traversal E)} :
    Γ.IsWalk x (a ++ b) y ↔ ∃ z, Γ.IsWalk x a z ∧ Γ.IsWalk z b y := by
  induction a generalizing x with
  | nil =>
    constructor
    · exact fun h => ⟨x, .nil x, h⟩
    · rintro ⟨z, h, h'⟩
      cases h
      exact h'
  | cons d a ih =>
    simp only [List.cons_append, cons_iff, ih]
    constructor
    · rintro ⟨heq, z, ha, hb⟩
      exact ⟨z, ⟨heq, ha⟩, hb⟩
    · rintro ⟨z, ⟨heq, ha⟩, hb⟩
      exact ⟨heq, z, ha, hb⟩

theorem IsWalk.append {x y z : X} {a b : List (Traversal E)}
    (ha : Γ.IsWalk x a y) (hb : Γ.IsWalk y b z) : Γ.IsWalk x (a ++ b) z :=
  append_iff.mpr ⟨y, ha, hb⟩

theorem oneEdge (d : Traversal E) : Γ.IsWalk (Γ.start d) [d] (Γ.finish d) :=
  .cons d rfl (.nil _)

private theorem eq_or_flip {d e : Traversal E} (h : e.1 = d.1) :
    e = d ∨ e = flip d := by
  rcases d with ⟨d, b⟩
  rcases e with ⟨e, b'⟩
  change e = d at h
  subst e
  cases b <;> cases b' <;> simp [flip]

private theorem exists_repeated {w : List (Traversal E)} (h : ¬ (w.map Prod.fst).Nodup) :
    ∃ a d b e c, w = a ++ d :: (b ++ e :: c) ∧ e.1 = d.1 := by
  induction w with
  | nil => simp at h
  | cons d w ih =>
    by_cases hm : d.1 ∈ w.map Prod.fst
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
      obtain ⟨b, c, rfl⟩ := List.append_of_mem he
      exact ⟨[], d, b, e, c, rfl, heq⟩
    · have htail : ¬ (w.map Prod.fst).Nodup := by
        intro h'
        apply h
        exact List.nodup_cons.mpr ⟨hm, h'⟩
      obtain ⟨a, d', b, e, c, rfl, heq⟩ := ih htail
      exact ⟨d :: a, d', b, e, c, rfl, heq⟩

/-- It is enough to check products along closed walks whose transition IDs are
pairwise distinct. -/
theorem closed_of_distinct (Γ : VisitGraph X E) (label : E → D)
    (test : ∀ {x w}, Γ.IsWalk x w x → (w.map Prod.fst).Nodup → walkValue label w = 1) :
    ∀ {x w}, Γ.IsWalk x w x → walkValue label w = 1 := by
  classical
  have aux (n : ℕ) : ∀ (w : List (Traversal E)) (x : X), w.length = n →
      Γ.IsWalk x w x → walkValue label w = 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w x hlen hw
      by_cases hn : (w.map Prod.fst).Nodup
      · exact test hw hn
      · obtain ⟨a, d, b, e, c, rfl, heq⟩ := exists_repeated hn
        obtain ⟨y, ha, hdbec⟩ := append_iff.mp hw
        obtain ⟨rfl, hbec⟩ := cons_iff.mp hdbec
        obtain ⟨z, hb, hec⟩ := append_iff.mp hbec
        obtain ⟨rfl, hc⟩ := cons_iff.mp hec
        have hlength : a.length + 1 + b.length + 1 + c.length = n := by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        rcases eq_or_flip heq with hsame | hflip
        · subst e
          have hs : Γ.IsWalk (Γ.start d) (d :: b) (Γ.start d) := .cons d rfl hb
          have hrest := ha.append (.cons d rfl hc)
          have heq₁ := ih (d :: b).length (by simp; omega) (d :: b) _ rfl hs
          have heq₂ := ih (a ++ d :: c).length (by simp; omega) (a ++ d :: c) _ rfl hrest
          have hsplit : a ++ d :: (b ++ d :: c) = a ++ (d :: b) ++ (d :: c) := by
            simp [List.append_assoc]
          rw [hsplit, List.append_assoc, walkValue_append, walkValue_append, heq₁, one_mul]
          simpa only [walkValue_append] using heq₂
        · subst e
          rw [start_flip] at hb
          rw [finish_flip] at hc
          have heq₁ := ih b.length (by omega) b _ rfl hb
          have heq₂ := ih (a ++ c).length (by simp; omega) (a ++ c) _ rfl (ha.append hc)
          have hcancel : walkValue label (d :: (b ++ flip d :: c)) = walkValue label c := by
            change directedValue label d * walkValue label (b ++ flip d :: c) = _
            rw [walkValue_append, heq₁, one_mul]
            change directedValue label d * (directedValue label (flip d) * walkValue label c) = _
            rw [directedValue_flip, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [walkValue_append, hcancel]
          simpa only [walkValue_append] using heq₂
  exact fun {x w} hw => aux w.length w x rfl hw

theorem closed_of_short [Fintype E] {L : ℕ} (hE : Fintype.card E ≤ L) (label : E → D)
    (test : ∀ {x w}, Γ.IsWalk x w x → w.length ≤ L → walkValue label w = 1) :
    ∀ {x w}, Γ.IsWalk x w x → walkValue label w = 1 := by
  apply closed_of_distinct Γ label
  intro x w hw hn
  apply test hw
  have hn' := hn.length_le_card
  simpa using hn'.trans hE

def reverseWalk (w : List (Traversal E)) : List (Traversal E) :=
  w.reverse.map flip

theorem IsWalk.reverse {x y : X} {w : List (Traversal E)} (hw : Γ.IsWalk x w y) :
    Γ.IsWalk y (reverseWalk w) x := by
  induction hw with
  | nil => exact .nil _
  | cons d hs tail ih =>
    rw [reverseWalk, List.reverse_cons, List.map_append]
    subst_vars
    exact ih.append (by simpa using oneEdge (Γ := Γ) (flip d))

@[simp]
theorem walkValue_reverse (label : E → D) (w : List (Traversal E)) :
    walkValue label (reverseWalk w) = (walkValue label w)⁻¹ := by
  induction w with
  | nil => simp [reverseWalk, walkValue]
  | cons d w ih =>
    change walkValue label (reverseWalk (d :: w)) =
      (directedValue label d * walkValue label w)⁻¹
    rw [show reverseWalk (d :: w) = reverseWalk w ++ [flip d] by
      simp [reverseWalk, List.reverse_cons], walkValue_append, ih]
    simp [walkValue]

private def connectedSetoid (Γ : VisitGraph X E) : Setoid X where
  r x y := ∃ w, Γ.IsWalk x w y
  iseqv := ⟨fun x => ⟨[], .nil x⟩,
    fun ⟨w, hw⟩ => ⟨reverseWalk w, hw.reverse⟩,
    fun ⟨w, hw⟩ ⟨z, hz⟩ => ⟨w ++ z, hw.append hz⟩⟩

/-- If all closed walks have value one, the labels come from a potential. -/
theorem exists_potential_of_closed (Γ : VisitGraph X E) (label : E → D)
    (test : ∀ {x w}, Γ.IsWalk x w x → walkValue label w = 1) :
    ∃ f : X → D, ∀ e, f (Γ.src e) * label e = f (Γ.dst e) := by
  classical
  let root (x : X) := Quotient.out (Quotient.mk (connectedSetoid Γ) x)
  have ex (x : X) : ∃ w, Γ.IsWalk (root x) w x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (connectedSetoid Γ) x))
  choose w hw using ex
  refine ⟨fun x => walkValue label (w x), ?_⟩
  intro e
  have hedge : Γ.IsWalk (Γ.src e) [(e, false)] (Γ.dst e) := oneEdge (e, false)
  have eqClass : Quotient.mk (connectedSetoid Γ) (Γ.src e) =
      Quotient.mk (connectedSetoid Γ) (Γ.dst e) := Quotient.sound ⟨_, hedge⟩
  have eroot : root (Γ.src e) = root (Γ.dst e) := congrArg Quotient.out eqClass
  have hloop : Γ.IsWalk (root (Γ.src e))
      ((w (Γ.src e) ++ [(e, false)]) ++ reverseWalk (w (Γ.dst e))) (root (Γ.src e)) := by
    refine ((hw _).append hedge).append ?_
    rw [eroot]
    exact (hw _).reverse
  have hv := test hloop
  rw [walkValue_append, walkValue_append, walkValue_reverse] at hv
  have hsingle : walkValue label [(e, false)] = label e := by simp [walkValue, directedValue]
  rw [hsingle] at hv
  exact eq_of_mul_inv_eq_one hv

/-- The product along a walk is the ratio of the two endpoint potentials. -/
theorem IsWalk.walkValue_eq {x y : X} {w : List (Traversal E)}
    (hw : Γ.IsWalk x w y) (label : E → D) (f : X → D)
    (hlabel : ∀ e, label e = (f (Γ.src e))⁻¹ * f (Γ.dst e)) :
    walkValue label w = (f x)⁻¹ * f y := by
  induction hw with
  | nil => simp [walkValue]
  | cons d hs tail ih =>
    change directedValue label d * walkValue label _ = _
    have hd : directedValue label d = (f (Γ.start d))⁻¹ * f (Γ.finish d) := by
      rcases d with ⟨e, b⟩
      cases b <;> simp [directedValue, start, finish, hlabel]
    rw [hd, hs, ih]
    simp [mul_assoc]

end VisitGraph
end Transfer
end RamseyGroups
