module

public import Groups.Transfer.FiberCosets
public import Mathlib.Algebra.Group.End

@[expose] public section

/-!
# Separating fibre products via a finite-index normal subgroup

A product of left cosets of subgroups of a normal subgroup can be rewritten as a
single left translate of a product of conjugated subgroups. Separability of the
latter products gives simultaneous finite separation of all bad profile products.
-/

open scoped Pointwise

namespace RamseyGroups
namespace SubgroupProfile

variable {ι G D : Type*} [Group G] [Group D]

def subgroupProduct {A : Type*} [Group A] (T : List (Subgroup A)) : Set A :=
  (T.map fun H => (H : Set A)).prod

/-- Finite-quotient separation of ordered products of finitely generated
subgroups, phrased in terms of the kernel of the quotient map. -/
def HasProductSeparation (A : Type*) [Group A] : Prop :=
  ∀ (T : List (Subgroup A)) (g : A), (∀ H ∈ T, H.FG) → g ∉ subgroupProduct T →
    ∃ N : FiniteIndexNormalSubgroup A, ∀ x ∈ subgroupProduct T, g⁻¹ * x ∉ N

structure TranslatedProduct (F : Subgroup G) where
  translate : G
  factors : List (Subgroup F)

namespace TranslatedProduct

variable {F : Subgroup G}

def carrier (T : TranslatedProduct F) : Set G :=
  (fun x : F => T.translate * (x : G)) '' subgroupProduct T.factors

private def prepend (a : G) (H : Subgroup G) (T : TranslatedProduct F) :
    TranslatedProduct F where
  translate := a * T.translate
  factors := ((H.map (MulAut.conj T.translate⁻¹).toMonoidHom).subgroupOf F) :: T.factors

private theorem conjugate_le (T : TranslatedProduct F) [F.Normal] {H : Subgroup G}
    (hH : H ≤ F) : H.map (MulAut.conj T.translate⁻¹).toMonoidHom ≤ F := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  exact Subgroup.Normal.conj_mem ‹F.Normal› y (hH hy) T.translate⁻¹

private theorem carrier_prepend (a : G) (H : Subgroup G) (T : TranslatedProduct F)
    [F.Normal] (hH : H ≤ F) :
    (prepend a H T).carrier = (({a} : Set G) * (H : Set G)) * T.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := hx
    change z ∈
      (((H.map (MulAut.conj T.translate⁻¹).toMonoidHom).subgroupOf F : Subgroup F) :
        Set F) * subgroupProduct T.factors at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hz
    obtain ⟨k, hk, hku⟩ := Subgroup.mem_map.mp
      (show (u : G) ∈ H.map (MulAut.conj T.translate⁻¹).toMonoidHom from hu)
    refine Set.mem_mul.mpr ⟨a * k, ?_, T.translate * (v : G), ⟨v, hv, rfl⟩, ?_⟩
    · rw [Set.singleton_mul]
      exact ⟨k, hk, rfl⟩
    · change (a * k) * (T.translate * (v : G)) =
        (a * T.translate) * ((u : G) * (v : G))
      rw [← hku]
      simp [mul_assoc]
  · intro hx
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp hx
    rw [Set.singleton_mul] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    obtain ⟨v, hv, rfl⟩ := hc
    let u : F := ⟨(MulAut.conj T.translate⁻¹) k,
      conjugate_le T hH (Subgroup.mem_map_of_mem _ hk)⟩
    have hu : u ∈ (H.map (MulAut.conj T.translate⁻¹).toMonoidHom).subgroupOf F :=
      Subgroup.mem_map_of_mem _ hk
    refine ⟨u * v, Set.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    change (a * T.translate) * ((u : G) * (v : G)) =
      (a * k) * (T.translate * (v : G))
    simp [u, mul_assoc]

private theorem factors_prepend_fg (a : G) (H : Subgroup G) (T : TranslatedProduct F)
    [F.Normal] (hH : H ≤ F) (hfg : H.FG) (ht : ∀ K ∈ T.factors, K.FG) :
    ∀ K ∈ (prepend a H T).factors, K.FG := by
  intro K hk
  rcases List.mem_cons.mp hk with rfl | hk
  · let _ : H.FG := hfg
    have hconj := conjugate_le T hH
    apply (Group.fg_iff_subgroup_fg _).mp
    exact Group.fg_of_surjective
      (f := (Subgroup.subgroupOfEquivOfLe hconj).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hconj).symm.surjective
  · exact ht K hk

theorem exists_separator [F.Normal] [F.FiniteIndex] (hSep : HasProductSeparation F)
    (T : TranslatedProduct F) (hFG : ∀ H ∈ T.factors, H.FG)
    (hbad : 1 ∉ T.carrier) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ x ∈ N, x ∉ T.carrier := by
  by_cases ht : T.translate ∈ F
  · let g : F := ⟨T.translate⁻¹, F.inv_mem ht⟩
    have hg : g ∉ subgroupProduct T.factors := by
      intro hg
      exact hbad ⟨g, hg, by simp [g]⟩
    obtain ⟨N, hN⟩ := hSep T.factors g hFG hg
    let M := N.toSubgroup.map F.subtype
    have hM : M ≤ F := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
      exact y.property
    have hrel : M.relIndex F = N.toSubgroup.index := by
      unfold Subgroup.relIndex
      congr 1
      exact Subgroup.comap_map_eq_self_of_injective F.subtype_injective N.toSubgroup
    let _ : M.FiniteIndex := ⟨by
      rw [← Subgroup.relIndex_mul_index hM, hrel]
      exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N.toSubgroup))
        (Subgroup.FiniteIndex.index_ne_zero (H := F))⟩
    refine ⟨FiniteIndexNormalSubgroup.ofSubgroup M.normalCore, ?_⟩
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    apply hN z hz
    have hxM := M.normalCore_le hx
    obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.mp hxM
    have hyeq : y = g⁻¹ * z := Subtype.ext (by simpa [g] using hyz)
    exact hyeq ▸ hy
  · refine ⟨FiniteIndexNormalSubgroup.ofSubgroup F, ?_⟩
    intro x hx hx'
    obtain ⟨z, _, rfl⟩ := hx'
    apply ht
    simpa using F.mul_mem hx (F.inv_mem z.2)

end TranslatedProduct

variable (p : ι → SubgroupProfile G D) (F : Subgroup G)
variable [F.Normal] [F.FiniteIndex]

/-- Every product of finitely many fibres is a finite union of translated
products of finitely generated subgroups of `F`. -/
theorem exists_finite_translatedProducts
    (hFinite : ∀ i, Finite ((p i).value.range)) (hFG : ∀ i, (p i).domain.FG)
    (v : List (ValueSyllable p)) :
    ∃ S : Finset (TranslatedProduct F),
      (∀ T ∈ S, ∀ H ∈ T.factors, H.FG) ∧
      ∀ x : G, x ∈ fiberProduct p v ↔ ∃ T ∈ S, x ∈ T.carrier := by
  classical
  induction v with
  | nil =>
    refine ⟨{⟨1, []⟩}, by simp, ?_⟩
    intro x
    simp [fiberProduct, TranslatedProduct.carrier, subgroupProduct, Set.mem_one, eq_comm]
  | cons u v ih =>
    let _ : Finite ((p u.1).value.range) := hFinite u.1
    let H := (p u.1).fiberKernel ⊓ F
    obtain ⟨R, hR⟩ := exists_finite_cosets u F
    obtain ⟨S, hS, hV⟩ := ih
    refine ⟨R.biUnion fun a => S.image (TranslatedProduct.prepend a H), ?_, ?_⟩
    · intro T hT
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hT
      obtain ⟨V, hVmem, hVeq⟩ := Finset.mem_image.mp ha
      rw [← hVeq]
      exact TranslatedProduct.factors_prepend_fg _ _ _ inf_le_right
        (fiberKernel_inf_fg _ F (hFG _)) (hS V hVmem)
    · intro x
      change x ∈ fiber p u * fiberProduct p v ↔ _
      rw [Set.mem_mul]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        obtain ⟨a, ha, hay⟩ := (hR y).mp hy
        obtain ⟨T, hT, hTz⟩ := (hV z).mp hz
        refine ⟨TranslatedProduct.prepend a H T,
          Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨T, hT, rfl⟩⟩, ?_⟩
        rw [TranslatedProduct.carrier_prepend _ _ _ inf_le_right]
        exact Set.mem_mul.mpr ⟨y, hay, z, hTz, rfl⟩
      · rintro ⟨T', hT', hx⟩
        obtain ⟨a, ha, ha'⟩ := Finset.mem_biUnion.mp hT'
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha'
        rw [TranslatedProduct.carrier_prepend _ _ _ inf_le_right] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
        exact ⟨y, (hR y).mpr ⟨a, ha, hy⟩, z, (hV z).mpr ⟨T, hT, hz⟩, rfl⟩

/-- The factor list need only be separable in the finite-index normal subgroup.
The resulting quotient of the original group preserves all bounded products
of profile values. -/
theorem exists_reflectsProductsAlong_of_product_separation [Finite ι] {L : ℕ}
    (hSep : HasProductSeparation F) (hFinite : ∀ i, Finite ((p i).value.range))
    (hFG : ∀ i, (p i).domain.FG) (h : ReflectsProducts p L) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ReflectsProductsAlong p (QuotientGroup.mk' N.toSubgroup) L := by
  apply exists_reflectsProductsAlong_quotient p hFinite h
  intro v _ hv
  obtain ⟨S, hS, hmem⟩ := exists_finite_translatedProducts p F hFinite hFG v
  have hSepS (T : S) : ∃ N : FiniteIndexNormalSubgroup G, ∀ x ∈ N, x ∉ T.1.carrier :=
    TranslatedProduct.exists_separator hSep T.1 (hS T.1 T.2)
      (fun h => hv ((hmem 1).mpr ⟨T.1, T.2, h⟩))
  choose N hN using hSepS
  obtain ⟨K, hK⟩ := exists_common_refinement N
  refine ⟨K, ?_⟩
  intro x hx hx'
  obtain ⟨T, hT, hxT⟩ := (hmem x).mp hx'
  exact hN ⟨T, hT⟩ x (hK ⟨T, hT⟩ hx) hxT

/-- The same finite quotient can be chosen injective on any prescribed finite
set, such as the union of the finite vertex groups of an amalgam. -/
theorem exists_reflectsProductsAlong_of_product_separation_and_injOn [Finite ι] {L : ℕ}
    (hSep : HasProductSeparation F) (hFinite : ∀ i, Finite ((p i).value.range))
    (hFG : ∀ i, (p i).domain.FG) (h : ReflectsProducts p L) (S : Finset G) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ReflectsProductsAlong p (QuotientGroup.mk' N.toSubgroup) L ∧
        Set.InjOn (QuotientGroup.mk' N.toSubgroup) (S : Set G) := by
  obtain ⟨N, hN⟩ := exists_reflectsProductsAlong_of_product_separation p F hSep hFinite hFG h
  let BadPair := {v : S × S // (v.1 : G) ≠ (v.2 : G)}
  have hSepPair (v : BadPair) :
      ∃ K : FiniteIndexNormalSubgroup G, (v.1.1 : G)⁻¹ * (v.1.2 : G) ∉ K := by
    let T : TranslatedProduct F := ⟨(v.1.1 : G)⁻¹ * (v.1.2 : G), []⟩
    have ht : T.translate ≠ 1 := fun heq => v.2 (eq_of_inv_mul_eq_one heq)
    have hbad : 1 ∉ T.carrier := by
      simpa [TranslatedProduct.carrier, subgroupProduct, Set.mem_one, T, eq_comm] using ht
    obtain ⟨K, hK⟩ := T.exists_separator hSep (by simp [T]) hbad
    exact ⟨K, fun hx => hK _ hx ⟨1, Set.one_mem_one, by simp [T]⟩⟩
  choose K hK using hSepPair
  obtain ⟨M, hM⟩ := exists_common_refinement K
  refine ⟨N ⊓ M, reflectsProductsAlong_quotient _ ?_, ?_⟩
  · intro w hw hmem
    exact hN w hw ((QuotientGroup.eq_one_iff _).mpr hmem.1)
  · intro x hx y hy heq
    by_contra hne
    let v : BadPair := ⟨(⟨x, hx⟩, ⟨y, hy⟩), hne⟩
    apply hK v
    have hmem : x⁻¹ * y ∈ (N ⊓ M).toSubgroup := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' (N ⊓ M).toSubgroup (x⁻¹ * y) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    exact hM v hmem.2

end SubgroupProfile
end RamseyGroups
