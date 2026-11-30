module

public import Groups.Transfer.ProfileStarCoset
public import Groups.Transfer.TransitionGluing
public import Mathlib.Tactic.Group

public section

/-!
# Local labels for paths in a star of groups

Changing an edge representative contributes the same correction at both of its
endpoints. Centre transitions use a single homomorphism, and leaf transitions
use one profile syllable between the two edge corrections.
-/

namespace RamseyGroups.SubgroupProfile.StarData

open Transfer
open StarAmalgam

universe u v w

variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable {p : J → SubgroupProfile G D} {edge : J}
variable (s : StarData (ι := ι) (C := C) p edge)

abbrev fullCenter := center s.attach (fun _ => (p edge).domain.subtype)
abbrev fullLeaf := leaf s.attach (fun _ => (p edge).domain.subtype)
abbrev fullCentralCoset := centralCoset s.attach (fun _ => (p edge).domain.subtype)
abbrev fullLeafCoset := leafCoset s.attach (fun _ => (p edge).domain.subtype)

abbrev fullEdgeCoset := edgeCoset (MonoidHom.id s.FullStar)

theorem fullCenter_injective : Function.Injective s.fullCenter :=
  center_injective _ _ s.attach_inj (fun _ => (p edge).domain.subtype_injective)

theorem fullLeaf_injective (i : ι) : Function.Injective (s.fullLeaf i) :=
  leaf_injective _ _ s.attach_inj (fun _ => (p edge).domain.subtype_injective) i

theorem fullCenter_attach (i : ι) (x : (p edge).domain) :
    s.fullCenter (s.attach i x) = s.fullLeaf i (x : G) :=
  DFunLike.congr_fun (center_comp_eq_leaf_comp s.attach (fun _ => (p edge).domain.subtype) i) x

/-- The factor relating two representatives of the same edge coset. -/
noncomputable def edgeAdjustment (i : ι) (g h : s.FullStar)
    (eq : s.fullEdgeCoset i g = s.fullEdgeCoset i h) : (p edge).domain :=
  ((edgeCoset_eq_iff (MonoidHom.id s.FullStar) i g h).mp eq).choose

@[simp]
theorem edgeAdjustment_center (i : ι) (g h : s.FullStar)
    (eq : s.fullEdgeCoset i g = s.fullEdgeCoset i h) :
    s.fullCenter (s.attach i (s.edgeAdjustment i g h eq)) = g⁻¹ * h :=
  ((edgeCoset_eq_iff (MonoidHom.id s.FullStar) i g h).mp eq).choose_spec

@[simp]
theorem edgeAdjustment_leaf (i : ι) (g h : s.FullStar)
    (eq : s.fullEdgeCoset i g = s.fullEdgeCoset i h) :
    s.fullLeaf i (s.edgeAdjustment i g h eq : G) = g⁻¹ * h := by
  rw [← s.fullCenter_attach, s.edgeAdjustment_center]

/-- The factor relating representatives of a central vertex. -/
noncomputable def centralDifference (g h : s.FullStar)
    (eq : s.fullCentralCoset g = s.fullCentralCoset h) : C :=
  ((centralCoset_eq_iff s.attach (fun _ => (p edge).domain.subtype) g h).mp eq).choose

@[simp]
theorem centralDifference_apply (g h : s.FullStar)
    (eq : s.fullCentralCoset g = s.fullCentralCoset h) :
    s.fullCenter (s.centralDifference g h eq) = g⁻¹ * h :=
  ((centralCoset_eq_iff s.attach (fun _ => (p edge).domain.subtype) g h).mp eq).choose_spec

/-- The factor relating representatives of a leaf vertex. -/
noncomputable def leafDifference (i : ι) (g h : s.FullStar)
    (eq : s.fullLeafCoset i g = s.fullLeafCoset i h) : G :=
  ((leafCoset_eq_iff s.attach (fun _ => (p edge).domain.subtype) i g h).mp eq).choose

@[simp]
theorem leafDifference_apply (i : ι) (g h : s.FullStar)
    (eq : s.fullLeafCoset i g = s.fullLeafCoset i h) :
    s.fullLeaf i (s.leafDifference i g h eq) = g⁻¹ * h :=
  ((leafCoset_eq_iff s.attach (fun _ => (p edge).domain.subtype) i g h).mp eq).choose_spec

/-- Two translated representatives retain the difference they had in a sub-star. -/
theorem mul_smallIntoFull_inv_mul (j : J) (a x y : s.SmallStar j) (g₀ : s.FullStar)
    (h : x⁻¹ * y = a) :
    (g₀ * s.smallIntoFull j x)⁻¹ * (g₀ * s.smallIntoFull j y) =
      s.smallIntoFull j a := by
  rw [← h, map_mul, map_inv, mul_inv_rev, mul_assoc, ← mul_assoc g₀⁻¹,
    inv_mul_cancel, one_mul]

private theorem adjust_difference {A : Type*} [Group A] {a b c d u v w : A}
    (hu : u = a⁻¹ * b) (hv : v = b⁻¹ * c) (hw : w = d⁻¹ * c) :
    u * v * w⁻¹ = a⁻¹ * d := by
  rw [hu, hv, hw]
  group

/-- Source and target labels for a leaf visit with two edge adjustments. -/
theorem leafTransition_of_representatives (i : ι) (a b c d base : s.FullStar)
    (ha : s.fullEdgeCoset i a = s.fullEdgeCoset i b)
    (hd : s.fullEdgeCoset i d = s.fullEdgeCoset i c) (x : Syllable p)
    (hx : s.fullLeaf i (x.2 : G) = b⁻¹ * c)
    (ha' : s.fullLeafCoset i base = s.fullLeafCoset i a)
    (hd' : s.fullLeafCoset i base = s.fullLeafCoset i d) :
    let t : LeafTransition p edge := ⟨s.edgeAdjustment i a b ha, x, (s.edgeAdjustment i d c hd)⁻¹⟩
    t.source = (s.leafDifference i base a ha')⁻¹ * s.leafDifference i base d hd' ∧
      t.target = (p edge).value (s.edgeAdjustment i a b ha) *
        (p x.1).value x.2 * ((p edge).value (s.edgeAdjustment i d c hd))⁻¹ := by
  dsimp only
  constructor
  · apply s.fullLeaf_injective i
    rw [LeafTransition.source, map_mul, map_mul, map_mul, map_inv, s.edgeAdjustment_leaf,
      hx, Subgroup.coe_inv, map_inv, s.edgeAdjustment_leaf, s.leafDifference_apply,
      s.leafDifference_apply, adjust_difference rfl rfl rfl]
    group
  · exact congrArg (fun z => (p edge).value (s.edgeAdjustment i a b ha) *
      (p x.1).value x.2 * z) (map_inv _ _)

/-- A centre visit has one common labelling homomorphism. The factors for the
ends need only be known in the central group, so this also permits junctions
with identity adjustments. -/
theorem centerTransition_of_representatives (a b c d base : s.FullStar) (u v w : C)
    (hu : s.fullCenter u = a⁻¹ * b) (hv : s.fullCenter v = b⁻¹ * c)
    (hw : s.fullCenter w = d⁻¹ * c)
    (ha : s.fullCentralCoset base = s.fullCentralCoset a)
    (hd : s.fullCentralCoset base = s.fullCentralCoset d) :
    s.centerValue u * s.centerValue v * (s.centerValue w)⁻¹ =
      (s.centerValue (s.centralDifference base a ha))⁻¹ *
        s.centerValue (s.centralDifference base d hd) := by
  simp only [← map_inv, ← map_mul]
  apply congrArg s.centerValue
  apply s.fullCenter_injective
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, s.centralDifference_apply,
    s.centralDifference_apply, adjust_difference hu hv hw]
  group

end RamseyGroups.SubgroupProfile.StarData
