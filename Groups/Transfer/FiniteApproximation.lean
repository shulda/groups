module

public import Groups.Transfer.FreeGroupProductSeparation

@[expose] public section

namespace RamseyGroups.SubgroupProfile

universe u

/-- In a virtually free ambient group, finite metric EPPA supplies a finite
quotient with descended profiles and the same bounded product condition. -/
theorem exists_finite_profile_quotient_of_metricEPPA {I : Type*} {G : Type u} {D : Type*}
    [Finite I] [Group G] [Group D] (p : I → SubgroupProfile G D)
    (F : Subgroup G) [F.Normal] [F.FiniteIndex] [IsFreeGroup F]
    (eppa : ∀ bound, FiniteBoundedMetricsHaveEPPA.{u} bound)
    (finiteRange : ∀ i, Finite (p i).value.range) (fg : ∀ i, (p i).domain.FG)
    {L : ℕ} (hL : 1 ≤ L) (hp : ReflectsProducts p L) (S : Finset G) :
    ∃ (N : FiniteIndexNormalSubgroup G)
      (h : ReflectsProductsAlong p (QuotientGroup.mk' N.toSubgroup) L),
      ReflectsProducts (imageProfiles h hL) L ∧
        Set.InjOn (QuotientGroup.mk' N.toSubgroup) (S : Set G) := by
  obtain ⟨N, hreflect, hinj⟩ :=
    exists_reflectsProductsAlong_of_product_separation_and_injOn p F
      (hasProductSeparation_of_isFreeGroup eppa) finiteRange fg hp S
  exact ⟨N, hreflect, hreflect.image hL, hinj⟩

end RamseyGroups.SubgroupProfile
