module

public import Groups.RibesZalesskii.CosetMetric
public import Groups.RibesZalesskii.FiniteApproximation
public import Groups.RibesZalesskii.ProductDistance
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Defs

public section

/-!
# Separating finite products of finitely generated subgroups

Rosendal's layered coset graph turns product non-membership into a distance
gap. Finite approximation by metric EPPA preserves this gap and the
stabilizer conditions of the subgroup generators.
-/

namespace RamseyGroups

open LayeredCosets

universe u

/-- Bounded integer metric EPPA implies separation of an element from a
nonempty finite product of finitely generated subgroups of a free group. -/
theorem separates_subgroup_product_of_eppa {ι : Type u} (n : ℕ)
    (H : Fin (n + 1) → Subgroup (FreeGroup ι)) (hfg : ∀ i, (H i).FG)
    (heppaInput : FiniteBoundedMetricsHaveEPPA.{u} (n + 1)) (g : FreeGroup ι)
    (hg : ¬ ∃ h : (i : Fin (n + 1)) → H i, g = (List.ofFn fun i => (h i).1).prod) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (q : FreeGroup ι →* Q),
      ¬ ∃ h : (i : Fin (n + 1)) → H i, q g = q (List.ofFn fun i => (h i).1).prod := by
  classical
  choose generators hclosure hfinite using fun i => (Subgroup.fg_iff (H i)).1 (hfg i)
  let p := base H
  let σ := translation H
  let A : BoundedNatMetric (n + 1) (Vertex H) := {
    dist := distance H
    dist_self := distance_self H
    eq_of_dist_eq_zero := fun {x y} => (distance_eq_zero_iff H x y).1
    dist_symm := distance_symm H
    dist_triangle := distance_triangle H
    dist_le := distance_le H
  }
  let testsAt (i : Fin (n + 1)) : Finset (FreeGroup ι × Vertex H) :=
    insert (1, p i) ((hfinite i).toFinset.image (fun a => (a, p i)))
  let tests := insert (g, p (Fin.last n)) ((Finset.univ : Finset (Fin (n + 1))).biUnion testsAt)
  have htestsAt (i : Fin (n + 1)) : testsAt i ⊆ tests := by
    intro pair hpair
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpair⟩)
  have htests_one (i : Fin (n + 1)) : (1, p i) ∈ tests :=
    htestsAt i (Finset.mem_insert_self _ _)
  have htests_gen (i : Fin (n + 1)) (a : FreeGroup ι) (ha : a ∈ generators i) :
      (a, p i) ∈ tests := by
    apply htestsAt i
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨a, ((hfinite i).mem_toFinset).mpr ha, rfl⟩)
  obtain ⟨s, Y, hY, B, f, τ, hf, hτiso, hτtests⟩ :=
    finite_isometric_approximation heppaInput A σ (distance_translation H) tests
  have hsbase (i : Fin (n + 1)) : p i ∈ s := by
    obtain ⟨hp, _, _⟩ := hτtests (1, p i) (htests_one i)
    exact hp
  let selected (i : Fin (n + 1)) : s := ⟨p i, hsbase i⟩
  let pY (i : Fin (n + 1)) := f (selected i)
  have hτbase (i) (a : H i) : τ a.1 (pY i) = pY i := by
    let stab := (MulAction.stabilizer (Equiv.Perm Y) (pY i)).comap τ
    have hsub : H i ≤ stab := by
      rw [← hclosure i]
      apply (Subgroup.closure_le stab).mpr
      intro b hb
      obtain ⟨hstart, hend, hfix⟩ := hτtests (b, p i) (htests_gen i b hb)
      have hbH : b ∈ H i := hclosure i ▸ Subgroup.subset_closure hb
      have hbfix : σ b (p i) = p i := translation_base_eq H i hbH
      change τ b (pY i) = pY i
      exact hfix.trans (congrArg f (Subtype.ext hbfix))
    exact hsub a.2
  have hnear (i : Fin n) : B.dist (pY i.castSucc) (pY i.succ) ≤ 1 := by
    calc
      B.dist (pY i.castSucc) (pY i.succ) = distance H (p i.castSucc) (p i.succ) :=
        hf (selected i.castSucc) (selected i.succ)
      _ ≤ 1 := (distance_base_succ H i).le
  have hfar : n < B.dist (pY 0) (τ g (pY (Fin.last n))) := by
    obtain ⟨hstart, hend, hgs⟩ := hτtests (g, p (Fin.last n)) (Finset.mem_insert_self _ _)
    have hτg : τ g (pY (Fin.last n)) = f ⟨σ g (p (Fin.last n)), hend⟩ := hgs
    rw [hτg]
    calc
      n < n + 1 := Nat.lt_succ_self n
      _ = distance H (p 0) (σ g (p (Fin.last n))) :=
        (distance_eq_of_not_mem_product H g hg).symm
      _ = B.dist (pY 0) (f ⟨σ g (p (Fin.last n)), hend⟩) :=
        (hf (selected 0) ⟨σ g (p (Fin.last n)), hend⟩).symm
  exact ⟨Equiv.Perm Y, inferInstance, inferInstance, τ,
    separates_product_of_distance τ B.dist B.dist_self B.dist_triangle hτiso n H pY
      hτbase hnear g hfar⟩

end RamseyGroups
