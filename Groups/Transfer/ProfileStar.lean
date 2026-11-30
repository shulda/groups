module

public import Groups.Transfer.Profiles
public import Groups.Transfer.StarAmalgam
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

/-!
# Lifting subgroup profiles to sub-stars

At each leaf the new profile restricts to the old profile on that leaf copy.
At the centre it is obtained by restricting one common homomorphism. The
sub-star injection is supplied by the exact preimages of the edge subgroups.
-/

namespace RamseyGroups
namespace SubgroupProfile

open Transfer

universe u v w

variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable (p : J → SubgroupProfile G D) (edge : J)

/-- The data needed to lift every profile through an amalgamation star. -/
structure StarData where
  attach : ι → (p edge).domain →* C
  attach_inj : ∀ i, Function.Injective (attach i)
  centerGroup : J → Subgroup C
  edgeComap : ∀ j i, (centerGroup j).comap (attach i) =
    (p j).domain.subgroupOf (p edge).domain
  centerValue : C →* D
  centerValue_attach : ∀ i x, centerValue (attach i x) = (p edge).value x

namespace StarData

variable {p edge}
variable (s : StarData (ι := ι) (C := C) p edge)

abbrev FullStar := StarAmalgam s.attach (fun _ => (p edge).domain.subtype)

abbrev SmallEdge (_s : StarData (ι := ι) (C := C) p edge) (j : J) := (p j).domain.subgroupOf (p edge).domain

def smallCenterAttach (j : J) (i : ι) : s.SmallEdge j →* s.centerGroup j :=
  ((s.attach i).comp (s.SmallEdge j).subtype).codRestrict (s.centerGroup j) (fun x => by
    change (x : (p edge).domain) ∈ (s.centerGroup j).comap (s.attach i)
    rw [s.edgeComap j i]
    exact x.2)

def smallLeafAttach (j : J) (_i : ι) : s.SmallEdge j →* (p j).domain :=
  ((p edge).domain.subtype.comp (s.SmallEdge j).subtype).codRestrict
    (p j).domain (fun x => x.2)

abbrev SmallStar (j : J) := StarAmalgam (s.smallCenterAttach j) (s.smallLeafAttach j)

theorem smallCenterAttach_injective (j : J) (i : ι) :
    Function.Injective (s.smallCenterAttach j i) := by
  intro x y heq
  apply Subtype.ext
  exact s.attach_inj i (congrArg Subtype.val heq)

theorem smallLeafAttach_injective (j : J) (i : ι) :
    Function.Injective (s.smallLeafAttach j i) := by
  intro x y heq
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : (p j).domain => (z : G)) heq

def smallIntoFull (j : J) : s.SmallStar j →* s.FullStar :=
  StarAmalgam.map (s.smallCenterAttach j) (s.smallLeafAttach j)
    s.attach (fun _ => (p edge).domain.subtype) (s.centerGroup j).subtype
    (fun _ => (p j).domain.subtype) (fun _ => (s.SmallEdge j).subtype)
    (fun _ => MonoidHom.ext fun _ => rfl) (fun _ => MonoidHom.ext fun _ => rfl)

theorem smallIntoFull_injective (j : J) : Function.Injective (s.smallIntoFull j) := by
  apply StarAmalgam.map_injective _ _ _ _
  · exact s.smallCenterAttach_injective j
  · exact s.smallLeafAttach_injective j
  · exact s.attach_inj
  · exact fun _ => (p edge).domain.subtype_injective
  · exact (s.centerGroup j).subtype_injective
  · exact fun _ => (p j).domain.subtype_injective
  · exact fun _ => (s.SmallEdge j).subtype_injective
  · intro i x hx
    obtain ⟨y, hy⟩ := hx
    have hym : y ∈ (s.centerGroup j).comap (s.attach i) := by
      change s.attach i y ∈ s.centerGroup j
      rw [hy]
      exact x.2
    rw [s.edgeComap j i] at hym
    exact ⟨⟨y, hym⟩, Subtype.ext hy⟩
  · intro i x hx
    obtain ⟨y, hy⟩ := hx
    have hym : y ∈ s.SmallEdge j := by
      change (y : G) ∈ (p j).domain
      change (y : G) = (x : G) at hy
      rw [hy]
      exact x.2
    exact ⟨⟨y, hym⟩, Subtype.ext hy⟩

@[simp]
theorem smallIntoFull_center (j : J) (x : s.centerGroup j) :
    s.smallIntoFull j (StarAmalgam.center (s.smallCenterAttach j) (s.smallLeafAttach j) x) =
      StarAmalgam.center s.attach (fun _ => (p edge).domain.subtype) (x : C) :=
  StarAmalgam.map_center _ _ _ _ _ _ _ _ _ x

@[simp]
theorem smallIntoFull_leaf (j : J) (i : ι) (x : (p j).domain) :
    s.smallIntoFull j (StarAmalgam.leaf (s.smallCenterAttach j) (s.smallLeafAttach j) i x) =
      StarAmalgam.leaf s.attach (fun _ => (p edge).domain.subtype) i (x : G) := by
  unfold smallIntoFull
  exact StarAmalgam.map_leaf (s.smallCenterAttach j) (s.smallLeafAttach j)
    s.attach (fun _ => (p edge).domain.subtype) (s.centerGroup j).subtype
    (fun _ => (p j).domain.subtype) (fun _ => (s.SmallEdge j).subtype) _ _ i x

def smallValue {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L) (j : J) :
    s.SmallStar j →* D :=
  StarAmalgam.lift (s.smallCenterAttach j) (s.smallLeafAttach j)
    (s.centerValue.comp (s.centerGroup j).subtype) (fun _ => (p j).value)
    (fun i => MonoidHom.ext fun x => by
      change s.centerValue (s.attach i x.1) = (p j).value ⟨(x.1 : G), x.2⟩
      rw [s.centerValue_attach]
      exact h.agree hL edge j x.1 x.1.2 x.2)

/-- The new profile is defined on the range of the injection of the sub-star. -/
noncomputable def liftedProfile {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L) (j : J) :
    SubgroupProfile s.FullStar D where
  domain := (s.smallIntoFull j).range
  value := (s.smallValue h hL j).comp
    (MonoidHom.ofInjective (s.smallIntoFull_injective j)).symm.toMonoidHom

@[simp]
theorem liftedProfile_apply {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L) (j : J)
    (x : s.SmallStar j) :
    (s.liftedProfile h hL j).value (MonoidHom.ofInjective (s.smallIntoFull_injective j) x) =
      s.smallValue h hL j x := by
  change s.smallValue h hL j
    ((MonoidHom.ofInjective (s.smallIntoFull_injective j)).symm
      (MonoidHom.ofInjective (s.smallIntoFull_injective j) x)) = s.smallValue h hL j x
  rw [MulEquiv.symm_apply_apply]

theorem smallValue_center {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L)
    (j : J) (x : s.centerGroup j) :
    s.smallValue h hL j (StarAmalgam.center (s.smallCenterAttach j) (s.smallLeafAttach j) x) =
      s.centerValue x :=
  StarAmalgam.lift_center _ _ _ _ _ x

theorem smallValue_leaf {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L)
    (j : J) (i : ι) (x : (p j).domain) :
    s.smallValue h hL j (StarAmalgam.leaf (s.smallCenterAttach j) (s.smallLeafAttach j) i x) =
      (p j).value x := by
  unfold smallValue
  exact StarAmalgam.lift_leaf (s.smallCenterAttach j) (s.smallLeafAttach j)
    (s.centerValue.comp (s.centerGroup j).subtype) (fun _ => (p j).value) _ i x

end StarData
end SubgroupProfile
end RamseyGroups
