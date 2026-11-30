module

public import Groups.Transfer.ProfileStar
public import Groups.Transfer.LinePower

public section

/-!
# The Hales–Jewett star and its profiles

The common edge group is a chosen profile domain. The centre is a power of
that group, with one leaf for each combinatorial line. The small central group
of a profile is the power of its intersection with the edge group.
-/

namespace RamseyGroups
namespace SubgroupProfile

open Transfer

universe u v w

variable {J : Type v} {G D K : Type u} {α : Type w} {I : Type}
  [Group G] [Group D] [Group K]
variable (p : J → SubgroupProfile G D) (edge : J)

@[expose] def evaluation (i : I) : (I → (p edge).domain) →* (p edge).domain where
  toFun x := x i
  map_mul' _ _ := rfl
  map_one' := rfl

/-- All charts satisfy the edge-comap criterion because every line has a
variable coordinate. A single fixed coordinate evaluates the centre. -/
@[expose] def halesJewettStar (coord : I) (read : (p edge).domain →* K) (includeK : K →* D)
    (read_value : includeK.comp read = (p edge).value)
    (sectionOf : α → K →* (p edge).domain)
    (section_correct : ∀ a x, read (sectionOf a x) = x)
    (section_preserves : ∀ j a (x : (p edge).domain), (x : G) ∈ (p j).domain →
      (sectionOf a (read x) : G) ∈ (p j).domain) :
    StarData (ι := Combinatorics.Line α I) (C := I → (p edge).domain) p edge where
  attach line := lineHom line read sectionOf
  attach_inj line := lineHom_injective line read sectionOf
  centerGroup j := Subgroup.pi Set.univ (fun _ => (p j).domain.subgroupOf (p edge).domain)
  edgeComap j line := by
    ext x
    change lineHom line read sectionOf x ∈
      Subgroup.pi Set.univ (fun _ => (p j).domain.subgroupOf (p edge).domain) ↔ _
    simpa only [Subgroup.mem_pi, Set.mem_univ, forall_true_left] using
      lineHom_mem_iff line read sectionOf ((p j).domain.subgroupOf (p edge).domain)
        (section_preserves j) x
  centerValue := (p edge).value.comp (evaluation p edge coord)
  centerValue_attach line x := by
    change (p edge).value (lineHom line read sectionOf x coord) = (p edge).value x
    rw [← read_value]
    change includeK (read (lineHom line read sectionOf x coord)) = includeK (read x)
    rw [map_lineHom line read sectionOf section_correct]

end SubgroupProfile
end RamseyGroups
