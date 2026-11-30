module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Group.Units.Equiv

public section

/-! Finite strong amalgamation by permutation actions on a grid of cosets. -/

namespace RamseyGroups

universe u v w x y

noncomputable section

open scoped Pointwise

variable {H : Type u} {G : Type v} {K : Type w} [Group H] [Group G] [Group K]

private def cosetRepresentative (f : H →* G) (p : (G ⧸ f.range) × H) : G :=
  p.1.out * f p.2

private theorem cosetRepresentative_quotient (f : H →* G) (p : (G ⧸ f.range) × H) :
    ((cosetRepresentative f p : G) : G ⧸ f.range) = p.1 := by
  have he : ((cosetRepresentative f p : G) : G ⧸ f.range) = (p.1.out : G ⧸ f.range) := by
    apply QuotientGroup.eq.mpr
    simp only [cosetRepresentative, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact ⟨p.2⁻¹, map_inv f p.2⟩
  exact he.trans (Quotient.out_eq' p.1)

private def cosetCoordinates (f : H →* G) (hf : Function.Injective f) :
    G ≃ (G ⧸ f.range) × H :=
  (Equiv.ofBijective (cosetRepresentative f) ⟨by
    rintro ⟨p, h⟩ ⟨q, k⟩ he
    have hpq : p = q := by
      simpa only [cosetRepresentative_quotient] using congrArg (fun z : G => (z : G ⧸ f.range)) he
    subst q
    exact Prod.ext rfl (hf (mul_left_cancel he)),
    fun z => by
      let q := (z : G ⧸ f.range)
      have hr : q.out⁻¹ * z ∈ f.range := QuotientGroup.eq.mp (Quotient.out_eq' q)
      obtain ⟨h, hh⟩ := hr
      exact ⟨(q, h), by simp [cosetRepresentative, hh]⟩⟩).symm

private theorem cosetCoordinates_fst (f : H →* G) (hf : Function.Injective f) (z : G) :
    (cosetCoordinates f hf z).1 = (z : G ⧸ f.range) := by
  have he : cosetRepresentative f (cosetCoordinates f hf z) = z :=
    (cosetCoordinates f hf).symm_apply_apply z
  exact (cosetRepresentative_quotient f _).symm.trans
    (congrArg (fun a : G => (a : G ⧸ f.range)) he)

private theorem cosetCoordinates_symm_apply (f : H →* G) (hf : Function.Injective f)
    (q : G ⧸ f.range) (h : H) :
    (cosetCoordinates f hf).symm (q, h) = q.out * f h := rfl

private theorem cosetCoordinates_mul (f : H →* G) (hf : Function.Injective f) (z : G) (h : H) :
    cosetCoordinates f hf (z * f h) =
      ((cosetCoordinates f hf z).1, (cosetCoordinates f hf z).2 * h) := by
  apply (cosetCoordinates f hf).symm.injective
  simp only [Equiv.symm_apply_apply, cosetCoordinates_symm_apply, map_mul, ← mul_assoc]
  have hz : (cosetCoordinates f hf z).1.out * f (cosetCoordinates f hf z).2 = z := by
    exact (cosetCoordinates f hf).symm_apply_apply z
  rw [hz]

private def reorderCoordinates {A : Type x} {B : Type y} (e : G ≃ A × H) :
    A × B × H ≃ G × B where
  toFun p := (e.symm (p.1, p.2.2), p.2.1)
  invFun p := ((e p.1).1, p.2, (e p.1).2)
  left_inv p := by simp
  right_inv p := by simp

private def swapCosetCoordinates {A : Type x} {B : Type y} :
    A × B × H ≃ B × A × H where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def permRep {A : Type x} {B : Type y} (e : A ≃ G × B) : G →* Equiv.Perm A where
  toFun g := e.trans ((Equiv.prodCongr (Equiv.mulRight g⁻¹) (Equiv.refl _)).trans e.symm)
  map_one' := by
    ext a
    change e.symm ((e a).1 * (1 : G)⁻¹, (e a).2) = a
    simp
  map_mul' g h := by
    ext a
    change e.symm ((e a).1 * (g * h)⁻¹, (e a).2) =
      e.symm ((e (e.symm ((e a).1 * h⁻¹, (e a).2))).1 * g⁻¹,
        (e (e.symm ((e a).1 * h⁻¹, (e a).2))).2)
    simp [mul_inv_rev, mul_assoc]

private theorem permRep_injective {A : Type x} {B : Type y} [Nonempty B]
    (e : A ≃ G × B) : Function.Injective (permRep e) := by
  classical
  intro g h hEq
  let b := Classical.choice (inferInstance : Nonempty B)
  have he := congrArg (fun σ : Equiv.Perm A => (e (σ (e.symm (1, b)))).1) hEq
  change (e (e.symm ((e (e.symm (1, b))).1 * g⁻¹, (e (e.symm (1, b))).2))).1 =
    (e (e.symm ((e (e.symm (1, b))).1 * h⁻¹, (e (e.symm (1, b))).2))).1 at he
  simpa using he

/-- Two finite groups with a common subgroup strongly amalgamate into a finite permutation group. -/
theorem finite_permutation_strong_amalgamation [Finite G] [Finite K]
    (f : H →* G) (g : H →* K) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (Ω : Type (max u v w)) (_ : Finite Ω) (i : G →* Equiv.Perm Ω) (j : K →* Equiv.Perm Ω),
      Function.Injective i ∧ Function.Injective j ∧ i.comp f = j.comp g ∧
        ∀ a b, i a = j b → ∃ h, a = f h ∧ b = g h := by
  classical
  let : Finite H := Finite.of_injective f hf
  let Ω := (G ⧸ f.range) × (K ⧸ g.range) × H
  let eG : Ω ≃ G × (K ⧸ g.range) := reorderCoordinates (cosetCoordinates f hf)
  let eK : Ω ≃ K × (G ⧸ f.range) :=
    swapCosetCoordinates.trans (reorderCoordinates (cosetCoordinates g hg))
  let i := permRep eG
  let j := permRep eK
  have hi : Function.Injective i := permRep_injective eG
  have hj : Function.Injective j := permRep_injective eK
  have i_apply (a : G) (p : Ω) : i a p =
      ((cosetCoordinates f hf ((cosetCoordinates f hf).symm (p.1, p.2.2) * a⁻¹)).1,
        p.2.1, (cosetCoordinates f hf ((cosetCoordinates f hf).symm (p.1, p.2.2) * a⁻¹)).2) := rfl
  have j_apply (b : K) (p : Ω) : j b p =
      (p.1, (cosetCoordinates g hg ((cosetCoordinates g hg).symm (p.2.1, p.2.2) * b⁻¹)).1,
        (cosetCoordinates g hg ((cosetCoordinates g hg).symm (p.2.1, p.2.2) * b⁻¹)).2) := rfl
  have hcomp (h : H) : i (f h) = j (g h) := by
    apply Equiv.ext
    intro p
    rw [i_apply, j_apply, ← map_inv, ← map_inv, cosetCoordinates_mul, cosetCoordinates_mul]
    simp
  refine ⟨Ω, inferInstance, i, j, hi, hj, MonoidHom.ext hcomp, ?_⟩
  intro a b hab
  let q : G ⧸ f.range := (1 : G)
  let p : Ω := (q, (1 : K), 1)
  have he := congrArg (fun σ : Equiv.Perm Ω => (σ p).1) hab
  rw [i_apply, j_apply, cosetCoordinates_fst, cosetCoordinates_symm_apply, map_one, mul_one] at he
  change ((q.out * a⁻¹ : G) : G ⧸ f.range) = q at he
  have hq : (q.out : G ⧸ f.range) = q := Quotient.out_eq' q
  have ha := QuotientGroup.eq.mp (he.trans hq.symm)
  have hm : a ∈ f.range := by simpa [mul_inv_rev, mul_assoc] using ha
  obtain ⟨h, rfl⟩ := hm
  exact ⟨h, rfl, hj (hab.symm.trans (hcomp h))⟩

end
end RamseyGroups
