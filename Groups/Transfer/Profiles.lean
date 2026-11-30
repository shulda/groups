module

public import Mathlib.Data.List.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# Subgroup profiles and finite quotients

A profile is a homomorphism on a subgroup. The bounded product condition says that a
short list of elements from the profiled subgroups can multiply to one in the ambient
group only if its list of profile values also multiplies to one. This condition
gives agreement on overlaps and survives a quotient that separates all bad products.
-/

namespace RamseyGroups

structure SubgroupProfile (G D : Type*) [Group G] [Group D] where
  domain : Subgroup G
  value : domain →* D

namespace SubgroupProfile

variable {ι G D Q : Type*} [Group G] [Group D] [Group Q]

abbrev Syllable (p : ι → SubgroupProfile G D) := Σ i, (p i).domain

def sourceProduct {p : ι → SubgroupProfile G D} (w : List (Syllable p)) : G :=
  (w.map fun u => (u.2 : G)).prod

def targetProduct {p : ι → SubgroupProfile G D} (w : List (Syllable p)) : D :=
  (w.map fun u => (p u.1).value u.2).prod

/-- No product of length at most `L` with a nontrivial profile product is killed by `q`. -/
def ReflectsProductsAlong (p : ι → SubgroupProfile G D) (q : G →* Q) (L : ℕ) : Prop :=
  ∀ w : List (Syllable p), w.length ≤ L → q (sourceProduct w) = 1 → targetProduct w = 1

/-- The bounded product condition in the original group. -/
def ReflectsProducts (p : ι → SubgroupProfile G D) (L : ℕ) : Prop :=
  ∀ w : List (Syllable p), w.length ≤ L → sourceProduct w = 1 → targetProduct w = 1

variable {p : ι → SubgroupProfile G D} {L K : ℕ} {q : G →* Q}

theorem ReflectsProducts.mono (h : ReflectsProducts p L) (hKL : K ≤ L) :
    ReflectsProducts p K :=
  fun w hw hp => h w (hw.trans hKL) hp

theorem ReflectsProductsAlong.of_id (h : ReflectsProducts p L) :
    ReflectsProductsAlong p (MonoidHom.id G) L :=
  h

theorem ReflectsProducts.agree (h : ReflectsProducts p L) (hL : 2 ≤ L)
    (i j : ι) (x : G) (hi : x ∈ (p i).domain) (hj : x ∈ (p j).domain) :
    (p i).value ⟨x, hi⟩ = (p j).value ⟨x, hj⟩ := by
  let a : (p i).domain := ⟨x, hi⟩
  let b : (p j).domain := ⟨x, hj⟩
  let w : List (Syllable p) := [⟨i, a⟩, ⟨j, b⁻¹⟩]
  have hw : w.length ≤ L := hL
  have hs : sourceProduct w = 1 := by
    change x * (x⁻¹ * 1) = 1
    simp
  have ht := h w hw hs
  change (p i).value a * ((p j).value (b⁻¹) * 1) = 1 at ht
  simp only [map_inv, mul_one] at ht
  have ht' := congrArg (fun y => y * (p j).value b) ht
  simpa [mul_assoc, a, b] using ht'

/-- The profiles together give a well-defined map on the union of their domains.
The displayed map uses the identity outside that union. -/
theorem ReflectsProducts.exists_agreementMap (h : ReflectsProducts p L) (hL : 2 ≤ L) :
    ∃ back : G → D, ∀ i (x : (p i).domain), back (x : G) = (p i).value x := by
  classical
  let back (x : G) : D :=
    if hx : ∃ i, x ∈ (p i).domain then
      (p hx.choose).value ⟨x, hx.choose_spec⟩
    else 1
  refine ⟨back, ?_⟩
  intro i x
  have hx : ∃ j, (x : G) ∈ (p j).domain := ⟨i, x.property⟩
  dsimp only [back]
  rw [dite_eq_left hx]
  exact h.agree hL hx.choose i x hx.choose_spec x.property

/-- The map from the domain to its image subgroup. -/
def imageMap (s : SubgroupProfile G D) (q : G →* Q) :
    s.domain →* s.domain.map q where
  toFun x := ⟨q (x : G), Subgroup.apply_coe_mem_map q s.domain x⟩
  map_one' := Subtype.ext (q.map_one)
  map_mul' x y := Subtype.ext (q.map_mul (x : G) (y : G))

theorem imageMap_surjective (s : SubgroupProfile G D) (q : G →* Q) :
    Function.Surjective (s.imageMap q) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem ReflectsProductsAlong.kernel_le (h : ReflectsProductsAlong p q L)
    (hL : 1 ≤ L) (i : ι) : ((p i).imageMap q).ker ≤ (p i).value.ker := by
  intro x hx
  have hx' : q (x : G) = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  change (p i).value x = 1
  simpa [targetProduct] using h [⟨i, x⟩] hL (by simpa [sourceProduct] using hx')

/-- Descend an individual profile to the image of its domain. -/
noncomputable def imageProfile (s : SubgroupProfile G D) (q : G →* Q)
    (h : (s.imageMap q).ker ≤ s.value.ker) : SubgroupProfile Q D where
  domain := s.domain.map q
  value :=
    (QuotientGroup.lift _ s.value h).comp
      (QuotientGroup.liftEquiv _ (s.imageMap_surjective q) rfl).symm.toMonoidHom

@[simp]
theorem imageProfile_value_imageMap (s : SubgroupProfile G D) (q : G →* Q)
    (h : (s.imageMap q).ker ≤ s.value.ker) (x : s.domain) :
    (s.imageProfile q h).value (s.imageMap q x) = s.value x := by
  let e := QuotientGroup.liftEquiv (s.imageMap q).ker (s.imageMap_surjective q) rfl
  change QuotientGroup.lift _ s.value h (e.symm (s.imageMap q x)) = s.value x
  have hx : e.symm (s.imageMap q x) = (x : s.domain ⧸ (s.imageMap q).ker) := by
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hx]
  rfl

/-- The descended family of profiles. The singleton instances of the product
condition are enough for the individual homomorphisms to descend. -/
noncomputable def imageProfiles (h : ReflectsProductsAlong p q L) (hL : 1 ≤ L) :
    ι → SubgroupProfile Q D :=
  fun i => (p i).imageProfile q (h.kernel_le hL i)

private def imageSyllable (h : ReflectsProductsAlong p q L) (hL : 1 ≤ L)
    (u : Syllable p) : Syllable (imageProfiles h hL) :=
  ⟨u.1, (p u.1).imageMap q u.2⟩

private theorem imageSyllable_surjective (h : ReflectsProductsAlong p q L) (hL : 1 ≤ L) :
    Function.Surjective (imageSyllable h hL) := by
  rintro ⟨i, x⟩
  obtain ⟨y, hy⟩ := (p i).imageMap_surjective q x
  exact ⟨⟨i, y⟩, congrArg (Sigma.mk i) hy⟩

private theorem sourceProduct_image (h : ReflectsProductsAlong p q L) (hL : 1 ≤ L)
    (w : List (Syllable p)) :
    sourceProduct (w.map (imageSyllable h hL)) = q (sourceProduct w) := by
  induction w with
  | nil => simp [sourceProduct]
  | cons u w ih =>
    change q (u.2 : G) * sourceProduct (w.map (imageSyllable h hL)) =
      q ((u.2 : G) * sourceProduct w)
    rw [ih, map_mul]

private theorem targetProduct_image (h : ReflectsProductsAlong p q L) (hL : 1 ≤ L)
    (w : List (Syllable p)) :
    targetProduct (w.map (imageSyllable h hL)) = targetProduct w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    exact congrArg₂ (· * ·)
      (imageProfile_value_imageMap (p u.1) q (h.kernel_le hL u.1) u.2) ih

/-- Passing to image subgroups preserves the bounded product condition,
provided the map separates the products that would violate it. -/
theorem ReflectsProductsAlong.image (h : ReflectsProductsAlong p q L) (hL : 1 ≤ L) :
    ReflectsProducts (imageProfiles h hL) L := by
  intro w hw hs
  obtain ⟨v, rfl⟩ := List.map_surjective_iff.mpr (imageSyllable_surjective h hL) w
  rw [sourceProduct_image] at hs
  rw [targetProduct_image]
  exact h v (by simpa using hw) hs

theorem reflectsProductsAlong_quotient (N : Subgroup G) [N.Normal]
    (h : ∀ w : List (Syllable p), w.length ≤ L → sourceProduct w ∈ N → targetProduct w = 1) :
    ReflectsProductsAlong p (QuotientGroup.mk' N) L := by
  intro w hw hs
  exact h w hw ((QuotientGroup.eq_one_iff (sourceProduct w)).mp hs)

end SubgroupProfile
end RamseyGroups
