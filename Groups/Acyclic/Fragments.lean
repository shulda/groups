module

public import Mathlib.GroupTheory.Coset.Basic
public import Groups.Acyclic.DirectProduct
public import Mathlib.Algebra.Group.Subgroup.Lattice

public section

/-!
# Restricting the alphabet at a Cayley-chain seam

Each original coset block splits into smaller cosets on restricting its
alphabet. A smaller coset meeting a seam can meet only one smaller coset
on the other side. The intersections inherited from the seam agree on
the smaller alphabet.
-/

namespace RamseyGroups

open scoped Pointwise

universe u v

section

variable {I : Type u} {G : Type v} [Group G] {K : Set I → Subgroup G}
variable (hinter : ∀ D E, K D ⊓ K E = K (D ∩ E))
include hinter

private theorem leftCoset_inter_sameAnchor (D E : Set I) (x : G) :
    x • (K D : Set G) ∩ x • (K E : Set G) = x • (K (D ∩ E) : Set G) := by
  ext y
  simp only [Set.mem_inter_iff, mem_leftCoset_iff, SetLike.mem_coe, ← hinter, Subgroup.mem_inf]

theorem restrictedSeam_eq {D E M : Set I} (x : G) :
    x • (K (D ∩ M) : Set G) ∩ x • (K E : Set G) =
      x • (K D : Set G) ∩ x • (K (E ∩ M) : Set G) := by
  rw [leftCoset_inter_sameAnchor hinter, leftCoset_inter_sameAnchor hinter]
  have h : D ∩ M ∩ E = D ∩ (E ∩ M) :=
    (Set.inter_right_comm D M E).trans (Set.inter_assoc D E M)
  rw [h]

theorem restrictedSeam_as_coset {D E M : Set I} (x : G) :
    x • (K (D ∩ M) : Set G) ∩ x • (K E : Set G) =
      x • (K (D ∩ E ∩ M) : Set G) := by
  rw [leftCoset_inter_sameAnchor hinter, Set.inter_right_comm]

/-- At each seam, the fragment of one block meeting the seam determines
a unique fragment in the other block, and both have the same seam trace. -/
theorem fragment_seam_matching {D E M : Set I} {a b c x : G}
    (hx : x ∈ a • (K (D ∩ M) : Set G) ∩ b • (K E : Set G))
    (hxc : x ∈ c • (K (E ∩ M) : Set G))
    (hxD : x ∈ a • (K D : Set G)) :
    a • (K (D ∩ M) : Set G) ∩ b • (K E : Set G) =
      a • (K D : Set G) ∩ c • (K (E ∩ M) : Set G) := by
  have ha := (leftCoset_eq_iff (K (D ∩ M))).2 ((mem_leftCoset_iff a).1 hx.1)
  have hb := (leftCoset_eq_iff (K E)).2 ((mem_leftCoset_iff b).1 hx.2)
  have hc := (leftCoset_eq_iff (K (E ∩ M))).2 ((mem_leftCoset_iff c).1 hxc)
  have ha' := (leftCoset_eq_iff (K D)).2 ((mem_leftCoset_iff a).1 hxD)
  rw [ha, hb, hc, ha']
  exact restrictedSeam_eq hinter x

theorem fragment_seam_meets_unique {D E M : Set I} {a b c x y : G}
    (hx : x ∈ a • (K (D ∩ M) : Set G) ∩ b • (K E : Set G))
    (hy : y ∈ a • (K (D ∩ M) : Set G) ∩ b • (K E : Set G))
    (hxc : x ∈ c • (K (E ∩ M) : Set G)) :
    y ∈ c • (K (E ∩ M) : Set G) := by
  have hxD : x ∈ a • (K D : Set G) :=
    (mem_leftCoset_iff a).2 (subgroupOn_monotone hinter Set.inter_subset_left
      ((mem_leftCoset_iff a).1 hx.1))
  have hm := fragment_seam_matching hinter hx hxc hxD
  rw [hm] at hy
  exact hy.2

end

end RamseyGroups
