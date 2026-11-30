module

public import Groups.Transfer.AmalgamMaps

@[expose] public section

/-!
# The amalgamated product of a star of groups

Each leaf is first amalgamated with the central group over its own edge group.
The resulting binary amalgams are then amalgamated over their common central
group. This realizes the star even when the attaching maps into the centre vary.
-/

namespace RamseyGroups
namespace Transfer

open Monoid

universe u v w

def PairVertex (C L : Type u) : Bool → Type u
  | false => C
  | true => L

instance pairVertexGroup (C L : Type u) [Group C] [Group L] :
    (b : Bool) → Group (PairVertex C L b)
  | false => ‹Group C›
  | true => ‹Group L›

def pairEdge {C L E : Type u} [Group C] [Group L] [Group E]
    (c : E →* C) (l : E →* L) :
    (b : Bool) → E →* PairVertex C L b
  | false => c
  | true => l

variable {ι : Type v} {C : Type u} {P E : ι → Type u}
  [Group C] [∀ i, Group (P i)] [∀ i, Group (E i)]

variable (c : ∀ i, E i →* C) (l : ∀ i, E i →* P i)

abbrev BinaryAmalgam (i : ι) := PushoutI (pairEdge (c i) (l i))

def centerInBinary (i : ι) : C →* BinaryAmalgam c l i :=
  PushoutI.of (φ := pairEdge (c i) (l i)) false

def leafInBinary (i : ι) : P i →* BinaryAmalgam c l i :=
  PushoutI.of (φ := pairEdge (c i) (l i)) true

abbrev StarAmalgam := PushoutI (centerInBinary c l)

namespace StarAmalgam

def center : C →* StarAmalgam c l := PushoutI.base (centerInBinary c l)

def leaf (i : ι) : P i →* StarAmalgam c l :=
  (PushoutI.of i).comp (leafInBinary c l i)

theorem center_factor (i : ι) :
    (PushoutI.of (φ := centerInBinary c l) i).comp (centerInBinary c l i) = center c l :=
  PushoutI.of_comp_eq_base i

private theorem binaryEdges_injective (hc : ∀ i, Function.Injective (c i))
    (hl : ∀ i, Function.Injective (l i)) (i : ι) :
    ∀ b, Function.Injective (pairEdge (c i) (l i) b)
  | false => hc i
  | true => hl i

theorem center_injective (hc : ∀ i, Function.Injective (c i))
    (hl : ∀ i, Function.Injective (l i)) :
    Function.Injective (center c l) :=
  PushoutI.base_injective (φ := centerInBinary c l) fun i =>
    PushoutI.of_injective (φ := pairEdge (c i) (l i)) (binaryEdges_injective c l hc hl i) false

theorem leaf_injective (hc : ∀ i, Function.Injective (c i))
    (hl : ∀ i, Function.Injective (l i)) (i : ι) :
    Function.Injective (leaf c l i) :=
  (PushoutI.of_injective (φ := centerInBinary c l) (fun j =>
    PushoutI.of_injective (φ := pairEdge (c j) (l j))
      (binaryEdges_injective c l hc hl j) false) i).comp
    (PushoutI.of_injective (φ := pairEdge (c i) (l i)) (binaryEdges_injective c l hc hl i) true)

theorem center_comp_eq_leaf_comp (i : ι) :
    (center c l).comp (c i) = (leaf c l i).comp (l i) := by
  rw [← center_factor c l i, MonoidHom.comp_assoc, leaf, MonoidHom.comp_assoc]
  congr 1
  exact (PushoutI.of_comp_eq_base (φ := pairEdge (c i) (l i)) false).trans
    (PushoutI.of_comp_eq_base (φ := pairEdge (c i) (l i)) true).symm

theorem center_inf_leaf (hc : ∀ i, Function.Injective (c i))
    (hl : ∀ i, Function.Injective (l i)) (i : ι) :
    (center c l).range ⊓ (leaf c l i).range = ((center c l).comp (c i)).range := by
  let j := PushoutI.of (φ := centerInBinary c l) i
  have hj : Function.Injective j :=
    PushoutI.of_injective (φ := centerInBinary c l) (fun k =>
      PushoutI.of_injective (φ := pairEdge (c k) (l k))
        (binaryEdges_injective c l hc hl k) false) i
  rw [← center_factor c l i, leaf, MonoidHom.comp_assoc]
  change (j.comp (centerInBinary c l i)).range ⊓ (j.comp (leafInBinary c l i)).range =
    (j.comp ((centerInBinary c l i).comp (c i))).range
  simp only [MonoidHom.range_comp]
  rw [← Subgroup.map_inf _ _ _ hj]
  congr 1
  rw [← MonoidHom.range_comp]
  change (centerInBinary c l i).range ⊓ (leafInBinary c l i).range =
    ((PushoutI.of false).comp (pairEdge (c i) (l i) false)).range
  rw [PushoutI.of_comp_eq_base]
  exact PushoutI.inf_of_range_eq_base_range (binaryEdges_injective c l hc hl i)
    Bool.false_ne_true

variable {X : Type w} [Group X]

def binaryMap (f : C →* X) (g : ∀ i, P i →* X)
    (i : ι) : (b : Bool) → PairVertex C (P i) b →* X
  | false => f
  | true => g i

theorem binaryMap_edge (f : C →* X) (g : ∀ i, P i →* X)
    (h : ∀ i, f.comp (c i) = (g i).comp (l i)) (i : ι) :
    ∀ b, (binaryMap f g i b).comp (pairEdge (c i) (l i) b) = f.comp (c i)
  | false => rfl
  | true => (h i).symm

def binaryLift (f : C →* X) (g : ∀ i, P i →* X)
    (h : ∀ i, f.comp (c i) = (g i).comp (l i)) (i : ι) :
    BinaryAmalgam c l i →* X :=
  PushoutI.lift (binaryMap f g i) (f.comp (c i)) (binaryMap_edge c l f g h i)

def lift (f : C →* X) (g : ∀ i, P i →* X)
    (h : ∀ i, f.comp (c i) = (g i).comp (l i)) :
    StarAmalgam c l →* X :=
  PushoutI.lift (φ := centerInBinary c l) (binaryLift c l f g h) f (fun i => by
    apply MonoidHom.ext
    intro x
    change binaryLift c l f g h i (centerInBinary c l i x) = f x
    exact PushoutI.lift_of
      (binaryMap f g i) (f.comp (c i)) (binaryMap_edge c l f g h i) (i := false) x)

@[simp]
theorem lift_center (f : C →* X) (g : ∀ i, P i →* X)
    (h : ∀ i, f.comp (c i) = (g i).comp (l i)) (x : C) :
    lift c l f g h (center c l x) = f x := by
  simp [center, lift]

@[simp]
theorem lift_leaf (f : C →* X) (g : ∀ i, P i →* X)
    (h : ∀ i, f.comp (c i) = (g i).comp (l i)) (i : ι) (x : P i) :
    lift c l f g h (leaf c l i x) = g i x := by
  change lift c l f g h ((PushoutI.of (φ := centerInBinary c l) i)
    ((leafInBinary c l i) x)) = g i x
  rw [lift, PushoutI.lift_of]
  exact PushoutI.lift_of
    (binaryMap f g i) (f.comp (c i)) (binaryMap_edge c l f g h i) (i := true) x

theorem hom_ext {f g : StarAmalgam c l →* X}
    (hC : f.comp (center c l) = g.comp (center c l))
    (hP : ∀ i, f.comp (leaf c l i) = g.comp (leaf c l i)) : f = g := by
  apply PushoutI.hom_ext _ hC
  intro i
  apply PushoutI.hom_ext_nonempty
  intro b
  cases b
  · change (f.comp (PushoutI.of i)).comp (centerInBinary c l i) =
      (g.comp (PushoutI.of i)).comp (centerInBinary c l i)
    simpa only [MonoidHom.comp_assoc, center_factor] using hC
  · exact hP i

section Map

variable {C' : Type u} {P' E' : ι → Type u}
  [Group C'] [∀ i, Group (P' i)] [∀ i, Group (E' i)]
variable (c' : ∀ i, E' i →* C') (l' : ∀ i, E' i →* P' i)
variable (fC : C →* C') (fP : ∀ i, P i →* P' i) (fE : ∀ i, E i →* E' i)
variable (hC : ∀ i, fC.comp (c i) = (c' i).comp (fE i))
variable (hP : ∀ i, (fP i).comp (l i) = (l' i).comp (fE i))

def binaryVertexMap (i : ι) :
    (b : Bool) → PairVertex C (P i) b →* PairVertex C' (P' i) b
  | false => fC
  | true => fP i

include hC hP in
theorem binaryVertexMap_edge (i : ι) :
    ∀ b, (binaryVertexMap fC fP i b).comp (pairEdge (c i) (l i) b) =
      (pairEdge (c' i) (l' i) b).comp (fE i)
  | false => hC i
  | true => hP i

def binaryAmalgamMap (i : ι) :
    BinaryAmalgam c l i →* BinaryAmalgam c' l' i :=
  amalgamMap (binaryVertexMap fC fP i) (fE i)
    (binaryVertexMap_edge c l c' l' fC fP fE hC hP i)

theorem binaryAmalgamMap_center (i : ι) :
    (binaryAmalgamMap c l c' l' fC fP fE hC hP i).comp (centerInBinary c l i) =
      (centerInBinary c' l' i).comp fC := by
  apply MonoidHom.ext
  intro x
  exact amalgamMap_of (binaryVertexMap fC fP i) (fE i)
    (binaryVertexMap_edge c l c' l' fC fP fE hC hP i) false x

def map : StarAmalgam c l →* StarAmalgam c' l' :=
  amalgamMap (binaryAmalgamMap c l c' l' fC fP fE hC hP) fC
    (binaryAmalgamMap_center c l c' l' fC fP fE hC hP)

@[simp]
theorem map_center (x : C) :
    map c l c' l' fC fP fE hC hP (center c l x) = center c' l' (fC x) :=
  amalgamMap_base _ _ _ x

@[simp]
theorem map_leaf (i : ι) (x : P i) :
    map c l c' l' fC fP fE hC hP (leaf c l i x) = leaf c' l' i (fP i x) := by
  change amalgamMap _ _ _ (PushoutI.of (φ := centerInBinary c l) i (leafInBinary c l i x)) =
    PushoutI.of (φ := centerInBinary c' l') i (leafInBinary c' l' i (fP i x))
  rw [amalgamMap_of]
  congr 1

/-- A map of star diagrams is injective on their amalgams when all vertex and
edge maps are injective and each vertex map reflects membership in the image
of the appropriate edge group. -/
theorem map_injective (hc : ∀ i, Function.Injective (c i))
    (hl : ∀ i, Function.Injective (l i))
    (hc' : ∀ i, Function.Injective (c' i)) (hl' : ∀ i, Function.Injective (l' i))
    (hfC : Function.Injective fC) (hfP : ∀ i, Function.Injective (fP i))
    (hfE : ∀ i, Function.Injective (fE i))
    (hrC : ∀ i x, fC x ∈ (c' i).range → x ∈ (c i).range)
    (hrP : ∀ i x, fP i x ∈ (l' i).range → x ∈ (l i).range) :
    Function.Injective (map c l c' l' fC fP fE hC hP) := by
  have hf i : ∀ b, Function.Injective (binaryVertexMap fC fP i b)
    | false => hfC
    | true => hfP i
  have hr i : ∀ b x, binaryVertexMap fC fP i b x ∈ (pairEdge (c' i) (l' i) b).range →
      x ∈ (pairEdge (c i) (l i) b).range
    | false => hrC i
    | true => hrP i
  apply amalgamMap_injective _ _ _
  · intro i
    exact PushoutI.of_injective (φ := pairEdge (c i) (l i)) (binaryEdges_injective c l hc hl i) false
  · intro i
    exact PushoutI.of_injective (φ := pairEdge (c' i) (l' i))
      (binaryEdges_injective c' l' hc' hl' i) false
  · intro i
    exact amalgamMap_injective _ _ _ (binaryEdges_injective c l hc hl i)
      (binaryEdges_injective c' l' hc' hl' i) (hf i) (hr i) (hfE i)
  · intro i x hx
    exact (amalgamMap_mem_factor_iff _ _ _ (binaryEdges_injective c l hc hl i)
      (binaryEdges_injective c' l' hc' hl' i) (hf i) (hr i) false x).mp hx
  · exact hfC

end Map

end StarAmalgam
end Transfer
end RamseyGroups
