module

public import Groups.Transfer.FiniteStep

public section

/-!
# The initial finite transfer stage

Use the free product of the tables, realized as a star over trivial edge
groups. The canonical homomorphism back to the original group supplies the
profiles. A single finite quotient preserves any prescribed product bound.
-/

namespace RamseyGroups
namespace Transfer
namespace Stage

open SubgroupProfile

variable {D I J : Type} [Group D]
variable (table : I → Subgroup D) (region : J → Subgroup D)

private def trivialCenter (_i : I) : PUnit →* PUnit := 1
private def trivialLeaf (i : I) : PUnit →* table i := 1

private abbrev Initial := StarAmalgam (trivialCenter (I := I)) (trivialLeaf table)

private def initialLeaf (i : I) : table i →* Initial table :=
  StarAmalgam.leaf (trivialCenter (I := I)) (trivialLeaf table) i

private def original : Initial table →* D :=
  StarAmalgam.lift (trivialCenter (I := I)) (trivialLeaf table)
    1 (fun i => (table i).subtype) (fun _ => by ext; simp [trivialCenter, trivialLeaf])

@[simp]
private theorem original_leaf (i : I) (x : table i) : original table (initialLeaf table i x) = x :=
  StarAmalgam.lift_leaf (trivialCenter (I := I)) (trivialLeaf table)
    1 (fun b => (table b).subtype) _ i x

private def initialDomain (H : Subgroup D) : Subgroup (Initial table) :=
  ⨆ i, (H.subgroupOf (table i)).map (initialLeaf table i)

private def initialProfile (j : J) : SubgroupProfile (Initial table) D :=
  ⟨initialDomain table (region j), (original table).comp (initialDomain table (region j)).subtype⟩

private theorem initialDomain_covered (j : J) (i : I) (x : table i) (hx : (x : D) ∈ region j) :
    initialLeaf table i x ∈ (initialProfile table region j).domain :=
  (show ((region j).subgroupOf (table i)).map (initialLeaf table i) ≤
    initialDomain table (region j) from
      le_iSup (fun b => ((region j).subgroupOf (table b)).map (initialLeaf table b)) i) ⟨x, hx, rfl⟩

private theorem initialProfile_range (j : J) :
    (initialProfile table region j).value.range ≤ region j := by
  rintro _ ⟨x, rfl⟩
  have h : initialDomain table (region j) ≤ (region j).comap (original table) := by
    apply iSup_le
    intro i y hy
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    change original table (initialLeaf table i z) ∈ region j
    rw [original_leaf]
    exact hz
  exact h x.2

private theorem initialProfile_reflects (L : ℕ) :
    ReflectsProducts (initialProfile table region) L := by
  intro w _ hw
  change (w.map fun u => original table u.2).prod = 1
  have h : (w.map fun u => original table u.2).prod = original table (sourceProduct w) := by
    rw [sourceProduct, map_list_prod, List.map_map]
    rfl
  rw [h, hw, map_one]

theorem exists_initial_stage [Finite I] [Finite J] (finiteTable : ∀ i, Finite (table i))
    (finiteRegion : ∀ j, Finite (region j))
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (A : Stage table) (s : TrackedProfiles A region), ReflectsProducts s.profile L := by
  let _ := finiteTable
  obtain ⟨F, fN, fI, fFree⟩ := StarAmalgam.exists_normal_finiteIndex_free
    (c := trivialCenter (I := I)) (l := trivialLeaf table)
    (fun _ => Function.injective_of_subsingleton _) (fun _ => Function.injective_of_subsingleton _)
  let _ := fN
  let _ := fI
  let _ := fFree
  let p := initialProfile table region
  have hFin (j : J) : Finite (p j).value.range := by
    let _ := finiteRegion j
    exact Finite.of_injective (Subgroup.inclusion (initialProfile_range table region j))
      (Subgroup.inclusion_injective _)
  have hFG (j : J) : (p j).domain.FG := by
    apply Subgroup.FG.iSup
    intro i
    have hfin : Finite ((region j).subgroupOf (table i)) := inferInstance
    infer_instance
  obtain ⟨N, hreflect, hst, _⟩ := exists_finite_profile_quotient_of_metricEPPA p F
    eppa hFin hFG hL (initialProfile_reflects table region L) ∅
  let q := QuotientGroup.mk' N.toSubgroup
  let f (i : I) := q.comp (initialLeaf table i)
  let A : Stage table := {
    Host := Initial table ⧸ N.toSubgroup
    lifts := fun i => {f i}
    inhabited := fun i => ⟨f i, rfl⟩ }
  let u := imageProfiles hreflect hL
  have img (i : I) (j : J) (x : table i) (hx : (x : D) ∈ region j) :
      ∃ (y : (u j).domain), (y : A.Host) = f i x ∧ (u j).value y = x := by
    let v : (p j).domain := ⟨initialLeaf table i x, initialDomain_covered table region j i x hx⟩
    refine ⟨(p j).imageMap q v, rfl, ?_⟩
    have hq : (u j).value ((p j).imageMap q v) = (p j).value v := imageProfile_value_imageMap _ _ _ _
    rw [hq]
    exact original_leaf table i x
  have hdom (i : I) (j : J) (e : table i →* A.Host) (he : e ∈ A.lifts i)
      (x : table i) (hx : (x : D) ∈ region j) : e x ∈ (u j).domain := by
    change e = f i at he
    subst e
    obtain ⟨v, hq, _⟩ := img i j x hx
    exact hq ▸ v.2
  let s : TrackedProfiles A region := {
    profile := u
    value_le := by
      intro j y hy
      obtain ⟨z, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := (p j).imageMap_surjective q z
      have hq : (u j).value ((p j).imageMap q v) = (p j).value v := imageProfile_value_imageMap _ _ _ _
      rw [hq]
      exact initialProfile_range table region j ⟨v, rfl⟩
    domain_mem := hdom
    value_eq := by
      intro i j e he x hx
      change e = f i at he
      subst e
      obtain ⟨v, hq, hv⟩ := img i j x hx
      have eq : (⟨f i x, hdom i j (f i) rfl x hx⟩ : (u j).domain) = v := Subtype.ext hq.symm
      exact (congrArg (u j).value eq).trans hv }
  exact ⟨A, s, hst⟩

end Stage
end Transfer
end RamseyGroups
