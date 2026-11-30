module

public import Groups.RibesZalesskii
public import Groups.Transfer.CosetProductSeparation
public import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

@[expose] public section

/-!
# Subgroup product separation for the transfer theorem
-/

open scoped Pointwise

namespace RamseyGroups.SubgroupProfile

universe u

/-- The metric separation supplies the kernel avoidance form used to
preserve bounded products in the finite-family transfer. -/
theorem freeGroup_hasProductSeparation_of_eppa {ι : Type u}
    (heppa : ∀ D, FiniteBoundedMetricsHaveEPPA.{u} D) :
    HasProductSeparation (FreeGroup ι) := by
  intro T g hfg hg
  let T' := T ++ [⊥]
  let factors (i : Fin (T.length + 1)) : Subgroup (FreeGroup ι) :=
    T'[i.val]'(by simpa [T'] using i.isLt)
  have hlist : List.ofFn factors = T' := by
    refine List.ext_getElem (by simp [T']) ?_
    intro i hi hi'
    rw [List.getElem_ofFn]
  have hfactors (i : Fin (T.length + 1)) : (factors i).FG := by
    have hm : factors i ∈ T' := List.getElem_mem _
    rcases List.mem_append.mp hm with hm | hm
    · exact hfg _ hm
    · have hbot : factors i = ⊥ := List.mem_singleton.mp hm
      rw [hbot]
      exact (Subgroup.fg_iff _).mpr ⟨∅, Subgroup.closure_empty, Set.finite_empty⟩
  have hone : ((⊥ : Subgroup (FreeGroup ι)) : Set (FreeGroup ι)) = 1 := Subgroup.coe_bot
  have happend : subgroupProduct T' = subgroupProduct T := by
    simp [T', subgroupProduct, hone]
  have hproduct_eq :
      subgroupProduct T = (List.ofFn fun i => (factors i : Set (FreeGroup ι))).prod := by
    calc
      subgroupProduct T = subgroupProduct T' := happend.symm
      _ = subgroupProduct (List.ofFn factors) := congrArg subgroupProduct hlist.symm
      _ = (List.ofFn fun i => (factors i : Set (FreeGroup ι))).prod := by
        let asSet (H : Subgroup (FreeGroup ι)) : Set (FreeGroup ι) := H
        change (List.map id ((List.ofFn factors).flatMap (fun H => [asSet H]))).prod = _
        simp only [← List.map_eq_flatMap, List.map_ofFn]
        rfl
  have hprod (x : FreeGroup ι) :
      x ∈ subgroupProduct T ↔
        ∃ a : (i : Fin (T.length + 1)) → factors i,
          x = (List.ofFn fun i => (a i).1).prod := by
    rw [hproduct_eq, Set.mem_prod_list_ofFn]
    constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩
  obtain ⟨Q, hQ, hfin, q, hsep⟩ := separates_subgroup_product_of_eppa T.length factors
    hfactors (heppa (T.length + 1)) g (fun h => hg ((hprod g).mpr h))
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup q.ker, ?_⟩
  intro x hx hker
  obtain ⟨a, ha⟩ := (hprod x).mp hx
  have hker' : q (g⁻¹ * x) = 1 := hker
  have heq : q g = q x := by
    calc
      q g = q g * q (g⁻¹ * x) := by rw [hker', mul_one]
      _ = q x := by rw [← map_mul, mul_inv_cancel_left]
  exact hsep ⟨a, heq.trans (congrArg q ha)⟩

private theorem subgroupProduct_map {A B : Type*} [Group A] [Group B]
    (f : A →* B) (T : List (Subgroup A)) :
    subgroupProduct (T.map fun H => H.map f) = f '' subgroupProduct T := by
  induction T with
  | nil => simp [subgroupProduct, Set.image_one]; rfl
  | cons H T ih =>
    change (↑(H.map f) : Set B) * subgroupProduct (T.map fun K => K.map f) =
      f '' ((H : Set A) * subgroupProduct T)
    rw [Set.image_mul, ih]
    rfl

/-- Subgroup product separation is invariant under group isomorphism. -/
theorem hasProductSeparation_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hsep : HasProductSeparation B) : HasProductSeparation A := by
  intro T g hfg hg
  let T' := T.map fun H => H.map e.toMonoidHom
  have hfg' (H : Subgroup B) (hH : H ∈ T') : H.FG := by
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hH
    apply (Subgroup.fg_iff_submonoid_fg _).mpr
    exact ((Subgroup.fg_iff_submonoid_fg K).mp (hfg K hK)).map e.toMonoidHom
  have hprod (x : A) : e x ∈ subgroupProduct T' ↔ x ∈ subgroupProduct T := by
    rw [subgroupProduct_map]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact e.injective heq ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  obtain ⟨N, hN⟩ := hsep T' (e g) hfg' (fun h => hg ((hprod g).mp h))
  refine ⟨N.comap e.toMonoidHom, ?_⟩
  intro x hx hbad
  apply hN (e x) ((hprod x).mpr hx)
  change e (g⁻¹ * x) ∈ N at hbad
  simpa only [map_mul, map_inv] using hbad

/-- Bounded metric EPPA at every diameter bound gives subgroup product
separation for any group with a free basis. -/
theorem hasProductSeparation_of_isFreeGroup {G : Type u} [Group G] [IsFreeGroup G]
    (heppa : ∀ D, FiniteBoundedMetricsHaveEPPA.{u} D) :
    HasProductSeparation G :=
  hasProductSeparation_of_mulEquiv (IsFreeGroup.toFreeGroup G)
    (freeGroup_hasProductSeparation_of_eppa heppa)

end RamseyGroups.SubgroupProfile
