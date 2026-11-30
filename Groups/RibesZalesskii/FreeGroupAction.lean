module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Checking a free-group action on finitely many points

For a finite set of tests `(g, x)`, one can protect all the word paths from
`x` to `g • x` in a single finite set. Agreement on restrictions of the free
generators to this set then implies agreement on every test.
-/

namespace RamseyGroups

universe u v w

variable {ι : Type u} {X : Type v} {Y : Type w}

/-- An action on images of the points of `s` agrees with the original action
on a generator whenever both the start and the end lie in `s`. -/
def AgreesOnGenerators (σ : FreeGroup ι →* Equiv.Perm X)
    (τ : FreeGroup ι →* Equiv.Perm Y) (s : Finset X) (f : s → Y) : Prop :=
  ∀ (a : ι) (x : s) (h : σ (FreeGroup.of a) x.1 ∈ s),
    τ (FreeGroup.of a) (f x) = f ⟨σ (FreeGroup.of a) x.1, h⟩

private theorem finiteSupport (σ : FreeGroup ι →* Equiv.Perm X) (g : FreeGroup ι) :
    ∀ x : X, ∃ s : Finset X, x ∈ s ∧ σ g x ∈ s ∧
      ∀ t : Finset X, s ⊆ t →
        ∀ {Y : Type w} (τ : FreeGroup ι →* Equiv.Perm Y) (f : t → Y),
          AgreesOnGenerators σ τ t f →
          ∀ (hx : x ∈ t) (hgx : σ g x ∈ t),
            τ g (f ⟨x, hx⟩) = f ⟨σ g x, hgx⟩ := by
  classical
  induction g with
  | one =>
    intro x
    refine ⟨{x}, by simp, by simp, ?_⟩
    intro t ht Y τ f h hx hgx
    rw [τ.map_one, Equiv.Perm.one_apply]
    apply congrArg f
    apply Subtype.ext
    exact (by rw [σ.map_one, Equiv.Perm.one_apply] : σ 1 x = x).symm
  | of a =>
    intro x
    refine ⟨{x, σ (FreeGroup.of a) x}, by simp, by simp, ?_⟩
    intro t ht Y τ f h hx hgx
    exact h a ⟨x, hx⟩ hgx
  | inv_of a ih =>
    intro x
    let y := σ ((FreeGroup.of a)⁻¹) x
    have hy : σ (FreeGroup.of a) y = x := by
      change σ (FreeGroup.of a) (σ ((FreeGroup.of a)⁻¹) x) = x
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply]
    obtain ⟨s, hs, hs', htest⟩ := ih y
    refine ⟨s, hy ▸ hs', hs, ?_⟩
    intro t ht Y τ f h hx hgx
    have hh := htest t ht τ f h hgx (hy.symm ▸ hx)
    apply (τ (FreeGroup.of a)).injective
    simp only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply]
    exact (hh.trans (congrArg f (Subtype.ext hy))).symm
  | mul g h hg hh =>
    intro x
    obtain ⟨s₁, hx₁, hy₁, ho₁⟩ := hh x
    obtain ⟨s₂, hx₂, hy₂, ho₂⟩ := hg (σ h x)
    have hmul : σ (g * h) x = σ g (σ h x) := by
      rw [map_mul, Equiv.Perm.mul_apply]
    refine ⟨s₁ ∪ s₂, Finset.mem_union_left _ hx₁, hmul.symm ▸ Finset.mem_union_right _ hy₂, ?_⟩
    intro t ht Y τ f hf hx hghx
    have ht₁ : s₁ ⊆ t := Finset.subset_union_left.trans ht
    have ht₂ : s₂ ⊆ t := Finset.subset_union_right.trans ht
    have hy : σ h x ∈ t := ht₁ hy₁
    have hz : σ g (σ h x) ∈ t := ht₂ hy₂
    calc
      τ (g * h) (f ⟨x, hx⟩) = τ g (τ h (f ⟨x, hx⟩)) := by
        rw [map_mul, Equiv.Perm.mul_apply]
      _ = τ g (f ⟨σ h x, hy⟩) := by rw [ho₁ t ht₁ τ f hf hx hy]
      _ = f ⟨σ g (σ h x), hz⟩ := ho₂ t ht₂ τ f hf hy hz
      _ = f ⟨σ (g * h) x, hghx⟩ := congrArg f (Subtype.ext hmul.symm)

/-- There is a finite set of points containing the endpoints of every test
and on which generator agreement guarantees equivariance for every test. -/
theorem finite_test_support (σ : FreeGroup ι →* Equiv.Perm X)
    (tests : Finset (FreeGroup ι × X)) :
    ∃ s : Finset X,
      (∀ p ∈ tests, p.2 ∈ s ∧ σ p.1 p.2 ∈ s) ∧
      ∀ {Y : Type w} (τ : FreeGroup ι →* Equiv.Perm Y) (f : s → Y),
        AgreesOnGenerators σ τ s f →
        ∀ p ∈ tests, ∀ (hx : p.2 ∈ s) (hgx : σ p.1 p.2 ∈ s),
          τ p.1 (f ⟨p.2, hx⟩) = f ⟨σ p.1 p.2, hgx⟩ := by
  classical
  choose support hstart hend htest using
    (fun p : FreeGroup ι × X => finiteSupport.{u,v,w} σ p.1 p.2)
  let s := tests.biUnion support
  have hs : ∀ p ∈ tests, support p ⊆ s := by
    intro p hp z hz
    exact Finset.mem_biUnion.mpr ⟨p, hp, hz⟩
  refine ⟨s, fun p hp => ⟨hs p hp (hstart p), hs p hp (hend p)⟩, ?_⟩
  intro Y τ f h p hp hx hgx
  exact htest p s (hs p hp) τ f h hx hgx

end RamseyGroups
