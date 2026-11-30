module

public import Groups.Transfer.FiberProducts
public import Mathlib.GroupTheory.Schreier

@[expose] public section

/-!
# Coset decompositions of profile fibres

A profile fibre is a coset of the profile kernel, viewed as a subgroup of the
ambient group. Intersecting that kernel with a finite-index normal subgroup
expresses the fibre as a finite union of smaller cosets. These subgroups are
finitely generated under the hypotheses of finite-family transfer.
-/

open scoped Pointwise

namespace RamseyGroups
namespace SubgroupProfile

variable {ι G D : Type*} [Group G] [Group D]
variable {p : ι → SubgroupProfile G D}

/-- The kernel of the profile, viewed as a subgroup of the ambient group. -/
def fiberKernel (s : SubgroupProfile G D) : Subgroup G :=
  s.value.ker.map s.domain.subtype

theorem mem_fiber_iff {u : ValueSyllable p} {x : G} :
    x ∈ fiber p u ↔ ∃ hx : x ∈ (p u.1).domain,
      (p u.1).value ⟨x, hx⟩ = (u.2 : D) := by
  rcases u with ⟨i, d⟩
  constructor
  · rintro ⟨⟨j, a⟩, ha, rfl⟩
    have hij : j = i := congrArg Sigma.fst ha
    subst j
    refine ⟨a.2, ?_⟩
    have ha' : (⟨(p i).value a, ⟨a, rfl⟩⟩ : (p i).value.range) = d :=
      (@sigma_mk_injective ι (fun j => (p j).value.range) i) ha
    exact congrArg Subtype.val ha'
  · rintro ⟨hx, hd⟩
    refine ⟨⟨i, ⟨x, hx⟩⟩, ?_, rfl⟩
    exact congrArg (Sigma.mk i) (Subtype.ext hd)

theorem inv_mul_mem_fiberKernel {u : ValueSyllable p} {a b : G}
    (ha : a ∈ fiber p u) (hb : b ∈ fiber p u) :
    a⁻¹ * b ∈ (p u.1).fiberKernel := by
  obtain ⟨ha', hpa⟩ := mem_fiber_iff.mp ha
  obtain ⟨hb', hpb⟩ := mem_fiber_iff.mp hb
  refine Subgroup.mem_map.mpr ⟨(⟨a, ha'⟩ : (p u.1).domain)⁻¹ * ⟨b, hb'⟩, ?_, rfl⟩
  change (p u.1).value ((⟨a, ha'⟩ : (p u.1).domain)⁻¹ * ⟨b, hb'⟩) = 1
  rw [map_mul, map_inv, hpa, hpb, inv_mul_cancel]

theorem mul_mem_fiber {u : ValueSyllable p} {a b : G}
    (ha : a ∈ fiber p u) (hb : b ∈ (p u.1).fiberKernel) :
    a * b ∈ fiber p u := by
  obtain ⟨ha', hpa⟩ := mem_fiber_iff.mp ha
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hb
  refine mem_fiber_iff.mpr ⟨(p u.1).domain.mul_mem ha' z.2, ?_⟩
  change (p u.1).value ((⟨a, ha'⟩ : (p u.1).domain) * z) = (u.2 : D)
  rw [map_mul, hpa, MonoidHom.mem_ker.mp hz, mul_one]

/-- Every fibre is a finite union of left cosets of the part of its kernel in
`F`. The coset representatives are chosen from the finite image of the fibre in
`G ⧸ F`. -/
theorem exists_finite_cosets (u : ValueSyllable p) (F : Subgroup G)
    [F.Normal] [F.FiniteIndex] :
    ∃ R : Finset G, ∀ x : G, x ∈ fiber p u ↔
      ∃ a ∈ R, x ∈ ({a} : Set G) * (((p u.1).fiberKernel ⊓ F : Subgroup G) : Set G) := by
  classical
  let q := QuotientGroup.mk' F
  let Image := {y : G ⧸ F // y ∈ q '' fiber p u}
  let _ : Fintype Image := Fintype.ofFinite Image
  let rep (y : Image) : G := y.2.choose
  have rep_mem (y : Image) : rep y ∈ fiber p u := y.2.choose_spec.1
  have rep_eq (y : Image) : q (rep y) = (y : G ⧸ F) := y.2.choose_spec.2
  refine ⟨Finset.univ.image rep, ?_⟩
  intro x
  constructor
  · intro hx
    let y : Image := ⟨q x, ⟨x, hx, rfl⟩⟩
    refine ⟨rep y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Set.singleton_mul]
    refine ⟨(rep y)⁻¹ * x, ⟨inv_mul_mem_fiberKernel (rep_mem y) hx, ?_⟩, by simp⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((rep y)⁻¹ * x) = 1
    rw [map_mul, map_inv, rep_eq]
    change (q x)⁻¹ * q x = 1
    exact inv_mul_cancel _
  · rintro ⟨a, ha, hmem⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
    rw [Set.singleton_mul] at hmem
    obtain ⟨b, hb, rfl⟩ := hmem
    exact mul_mem_fiber (rep_mem y) hb.1

theorem fiberKernel_inf_fg (s : SubgroupProfile G D) (F : Subgroup G)
    [F.FiniteIndex] [Finite s.value.range] (hFG : s.domain.FG) :
    (s.fiberKernel ⊓ F).FG := by
  let K := s.value.ker ⊓ F.subgroupOf s.domain
  have hmap : K.map s.domain.subtype = s.fiberKernel ⊓ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
      exact ⟨Subgroup.mem_map.mpr ⟨z, hz.1, rfl⟩, hz.2⟩
    · rintro ⟨hx, hxF⟩
      obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
      exact Subgroup.mem_map.mpr ⟨z, ⟨hz, hxF⟩, rfl⟩
  rw [← hmap]
  let _ : Group.FG s.domain := (Group.fg_iff_subgroup_fg _).mpr hFG
  let _ : K.FG := (Group.fg_iff_subgroup_fg _).mp (inferInstance : Group.FG K)
  infer_instance

end SubgroupProfile
end RamseyGroups
