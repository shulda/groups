module

public import Groups.Transfer.Profiles
public import Groups.Transfer.Iteration
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

/-!
# Profiles that track a family of finite subgroups

Every chart element lying in a marked subgroup must occur in that profile's
domain and take its original value. This condition supplies the sections
used in each Hales–Jewett step and the final map back to the original group.
-/

namespace RamseyGroups
namespace Transfer
namespace Stage

open SubgroupProfile

variable {D I J : Type} [Group D] {table : I → Subgroup D}

structure TrackedProfiles (A : Stage table) (region : J → Subgroup D) where
  profile : J → SubgroupProfile A.Host D
  value_le : ∀ j, (profile j).value.range ≤ region j
  domain_mem : ∀ i j (e : table i →* A.Host), e ∈ A.lifts i →
    ∀ x : table i, (x : D) ∈ region j → e x ∈ (profile j).domain
  value_eq : ∀ i j (e : table i →* A.Host) (he : e ∈ A.lifts i)
    (x : table i) (hx : (x : D) ∈ region j),
    (profile j).value ⟨e x, domain_mem i j e he x hx⟩ = x

namespace TrackedProfiles

variable {A : Stage table} {region : J → Subgroup D} (s : TrackedProfiles A region)

def read (j : J) : (s.profile j).domain →* region j :=
  (s.profile j).value.codRestrict (region j) (fun x => s.value_le j ⟨x, rfl⟩)

theorem read_comp (j : J) : (region j).subtype.comp (s.read j) = (s.profile j).value :=
  rfl

/-- A tracked placement of a marked subgroup into a table gives a section of
the corresponding profile. -/
def sectionHom (j : J) (i : I) (e : table i →* A.Host) (he : e ∈ A.lifts i)
    (h : region j ≤ table i) : region j →* (s.profile j).domain :=
  (e.comp (Subgroup.inclusion h)).codRestrict (s.profile j).domain
    (fun x => s.domain_mem i j e he (Subgroup.inclusion h x) x.2)

theorem section_correct (j : J) (i : I) (e : table i →* A.Host) (he : e ∈ A.lifts i)
    (h : region j ≤ table i) (x : region j) :
    s.read j (s.sectionHom j i e he h x) = x := by
  apply Subtype.ext
  exact s.value_eq i j e he (Subgroup.inclusion h x) x.2

theorem section_mem (j k : J) (i : I) (e : table i →* A.Host) (he : e ∈ A.lifts i)
    (h : region j ≤ table i) (x : region j) (hx : (x : D) ∈ region k) :
    (s.sectionHom j i e he h x : A.Host) ∈ (s.profile k).domain :=
  s.domain_mem i k e he (Subgroup.inclusion h x) hx

/-- At product length two, all table lifts give a common map back to the
original group. -/
theorem exists_backMap {L : ℕ} (h : ReflectsProducts s.profile L) (hL : 2 ≤ L)
    (covers : ∀ i, ∃ j, table i ≤ region j) :
    ∃ back : A.Host → D, ∀ i (e : table i →* A.Host), e ∈ A.lifts i →
      ∀ x : table i, back (e x) = x := by
  obtain ⟨back, hback⟩ := h.exists_agreementMap hL
  refine ⟨back, ?_⟩
  intro i e he x
  obtain ⟨j, hj⟩ := covers i
  exact (hback j ⟨e x, s.domain_mem i j e he x (hj x.2)⟩).trans
    (s.value_eq i j e he x (hj x.2))

end TrackedProfiles
end Stage
end Transfer
end RamseyGroups
