module

public import Groups.Development.PermutationEuler
public import Groups.Development.LabelledMap
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RamseyGroups.PermutationEuler

open Equiv Equiv.Perm
open scoped BigOperators

variable {A : Type*}

/-- The orbit type and the size of one orbit, including singletons. -/
abbrev Orbit (p : Equiv.Perm A) := Quotient (Equiv.Perm.SameCycle.setoid p)

def orbit (p : Equiv.Perm A) (a : A) : Orbit p := Quotient.mk _ a

noncomputable def orbitDegree (p : Equiv.Perm A) (o : Orbit p) : Nat :=
  Nat.card {a // orbit p a = o}

theorem orbit_eq_iff (p : Equiv.Perm A) (a b : A) :
    orbit p a = orbit p b ↔ p.SameCycle a b :=
  Quotient.eq

variable [Fintype A]

theorem sum_orbitDegree (p : Equiv.Perm A) [Fintype (Orbit p)] :
    ∑ o : Orbit p, orbitDegree p o = Fintype.card A := by
  classical
  let (o : Orbit p) : Fintype {a // orbit p a = o} := Fintype.ofFinite _
  simp_rw [orbitDegree, Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (orbit p))

omit [Fintype A] in
theorem orbitDegree_eq_card_of_embedding (p : Equiv.Perm A) {N : Type*} [Fintype N]
    {a : A} (f : N ↪ A) (hrange : ∀ b, b ∈ Set.range f ↔ p.SameCycle a b) :
    orbitDegree p (orbit p a) = Fintype.card N := by
  let g : N → {b // orbit p b = orbit p a} :=
    fun i => ⟨f i, (orbit_eq_iff p (f i) a).mpr ((hrange _).mp ⟨i, rfl⟩).symm⟩
  have hg : Function.Bijective g := ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
    rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := (hrange b).mpr ((orbit_eq_iff p b a).mp hb).symm
    exact ⟨i, Subtype.ext hi⟩⟩
  rw [orbitDegree, Nat.card_congr (Equiv.ofBijective g hg).symm, Nat.card_eq_fintype_card]

theorem two_le_orbitDegree (p : Equiv.Perm A) (a : A) (ha : p a ≠ a) :
    2 ≤ orbitDegree p (orbit p a) := by
  classical
  let f : Bool → {b // orbit p b = orbit p a}
    | false => ⟨a, rfl⟩
    | true => ⟨p a, (orbit_eq_iff p (p a) a).mpr (((rfl : a = a).sameCycle p).apply_left)⟩
  have hf : Function.Injective f := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact (ha (congrArg Subtype.val he).symm).elim
    · exact (ha (congrArg Subtype.val he)).elim
    · rfl
  have hn := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_bool] at hn

theorem length_toList_eq_orbitDegree [DecidableEq A] (p : Equiv.Perm A) (a : A) (ha : p a ≠ a) :
    (p.toList a).length = orbitDegree p (orbit p a) := by
  let l := p.toList a
  let f : Fin l.length ↪ A := ⟨l.get, (nodup_toList p a).injective_get⟩
  rw [orbitDegree_eq_card_of_embedding p f, Fintype.card_fin]
  intro b
  change (∃ i, l.get i = b) ↔ _
  rw [← List.mem_iff_get]
  exact mem_toList_iff.trans (and_iff_left (mem_support.mpr ha))

omit [Fintype A] in
private theorem all_orbitDegree_eq (p : Equiv.Perm A) {k : Nat}
    (h : ∀ a : A, orbitDegree p (orbit p a) = k) :
    ∀ o : Orbit p, orbitDegree p o = k :=
  fun o => Quotient.inductionOn o h

variable [DecidableEq A]

/-- Counting the darts by their edge orbits. -/
theorem twice_cycleCount_of_degree_two (p : Equiv.Perm A)
    (h : ∀ a : A, orbitDegree p (orbit p a) = 2) :
    2 * cycleCount p = Fintype.card A := by
  classical
  let : Fintype (Orbit p) := Fintype.ofFinite _
  have hs := sum_orbitDegree p
  simp only [all_orbitDegree_eq p h, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  rw [cycleCount_eq_card_orbits, Nat.card_eq_fintype_card, Nat.mul_comm]
  exact hs

/-- A degree-two cycle increases the dart count deficit by one when all
other cycles have degree three. -/
theorem thrice_cycleCount_of_one_degree_two (p : Equiv.Perm A) (a : A)
    (ha : orbitDegree p (orbit p a) = 2)
    (h : ∀ b : A, ¬ p.SameCycle a b → orbitDegree p (orbit p b) = 3) :
    3 * cycleCount p = Fintype.card A + 1 := by
  classical
  let : Fintype (Orbit p) := Fintype.ofFinite _
  have hpoint (o : Orbit p) : orbitDegree p o + (if o = orbit p a then 1 else 0) = 3 := by
    induction o using Quotient.inductionOn with
    | _ b =>
      change orbitDegree p (orbit p b) + (if orbit p b = orbit p a then 1 else 0) = 3
      by_cases hb : orbit p b = orbit p a
      · simp [hb, ha]
      · have hb' : ¬ p.SameCycle a b := fun he => hb ((orbit_eq_iff p b a).mpr he.symm)
        simp [hb, h b hb']
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Orbit p))) rfl
    (fun o _ => hpoint o)
  rw [Finset.sum_add_distrib, sum_orbitDegree] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hs
  rw [cycleCount_eq_card_orbits, Nat.card_eq_fintype_card, Nat.mul_comm]
  exact hs.symm

/-- In a spherical bigon with all non-cap faces triangular, some vertex
apart from the two cap vertices has degree at most five. -/
theorem exists_low_degree_off_bigon (rotation : Equiv.Perm A) (a b : A)
    (ha : 2 ≤ orbitDegree rotation (orbit rotation a))
    (hb : 2 ≤ orbitDegree rotation (orbit rotation b))
    (hχ : 6 * cycleCount rotation = Fintype.card A + 10) :
    ∃ c : A, ¬ rotation.SameCycle a c ∧ ¬ rotation.SameCycle b c ∧
      orbitDegree rotation (orbit rotation c) ≤ 5 := by
  classical
  let : Fintype (Orbit rotation) := Fintype.ofFinite _
  by_contra! h
  have every (o : Orbit rotation) :
      6 ≤ orbitDegree rotation o +
        (if o = orbit rotation a then 4 else 0) +
        (if o = orbit rotation b then 4 else 0) := by
    induction o using Quotient.inductionOn with
    | _ c =>
      change 6 ≤ orbitDegree rotation (orbit rotation c) +
        (if orbit rotation c = orbit rotation a then 4 else 0) +
        (if orbit rotation c = orbit rotation b then 4 else 0)
      by_cases hca : orbit rotation c = orbit rotation a
      · rw [ite_eq_left hca, hca]
        omega
      by_cases hcb : orbit rotation c = orbit rotation b
      · rw [ite_eq_right hca, ite_eq_left hcb, hcb]
        omega
      · have hsmall := h c
          (fun he => hca ((orbit_eq_iff rotation c a).mpr he.symm))
          (fun he => hcb ((orbit_eq_iff rotation c b).mpr he.symm))
        rw [ite_eq_right hca, ite_eq_right hcb]
        omega
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Orbit rotation)))
    (fun o _ => every o)
  simp only [Finset.sum_add_distrib, sum_orbitDegree, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  have hcard : cycleCount rotation = Fintype.card (Orbit rotation) :=
    (cycleCount_eq_card_orbits _).trans Nat.card_eq_fintype_card
  rw [hcard] at hχ
  omega

end RamseyGroups.PermutationEuler

namespace RamseyGroups.MultiplicationTables.LabelledMap

open Equiv Equiv.Perm PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : RamseyGroups.MultiplicationTables ι G X}
variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

omit [Fintype A] [DecidableEq A] in
private theorem orbitDegree_of_pair (p : Equiv.Perm A) {a b : A} (hba : b ≠ a)
    (h : ∀ c, p.SameCycle a c ↔ c = a ∨ c = b) :
    orbitDegree p (orbit p a) = 2 := by
  let f : Bool ↪ A := {
    toFun := fun i => if i then b else a
    inj' := by
      intro i j he
      cases i <;> cases j <;> simp_all
  }
  rw [orbitDegree_eq_card_of_embedding p f]
  · exact Fintype.card_bool
  · intro c
    rw [h c]
    constructor
    · rintro ⟨i, rfl⟩
      cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩

omit [Fintype A] [DecidableEq A] in
private theorem orbitDegree_of_triple (p : Equiv.Perm A) {a b c : A}
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    (h : ∀ x, p.SameCycle a x ↔ x = a ∨ x = b ∨ x = c) :
    orbitDegree p (orbit p a) = 3 := by
  let f : Fin 3 ↪ A := {
    toFun := Fin.cases a (Fin.cases b (fun _ => c))
    inj' := by
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hba he.symm).elim
      · exact (hca he.symm).elim
      · exact (hba he).elim
      · rfl
      · exact (hcb he.symm).elim
      · exact (hca he).elim
      · exact (hcb he).elim
      · rfl
  }
  rw [orbitDegree_eq_card_of_embedding p f]
  · exact Fintype.card_fin 3
  · intro x
    rw [h x]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

private theorem flip_cycle_iff (a b : A) :
    M.flip.SameCycle a b ↔ b = a ∨ b = M.flip a := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg M.flip h)
      · exact Or.inl ((congrArg M.flip h).trans (M.flip_involutive a))
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact (SameCycle.refl _ _).apply_right

/-- Every vertex has degree at least two. A fixed rotation would make a face
traverse an edge and its reversal, forcing either a loop or equal cap labels. -/
theorem rotation_ne (a : A) : M.rotation a ≠ a := by
  intro heq
  have heq' : M.face (M.flip a) = a := heq
  by_cases h : M.face.SameCycle M.cap a
  · rcases (M.cap_cycle_iff a).mp h with rfl | rfl
    · exact M.flip_cap_ne_face_cap (M.face.injective (heq'.trans M.cap_period.symm))
    · have hflip : M.flip (M.face M.cap) = M.cap := M.face.injective heq'
      have h := congrArg M.flip hflip
      rw [M.flip_involutive] at h
      exact M.flip_cap_ne_face_cap h.symm
  · have href : M.flip a = M.face (M.face a) :=
      M.face.injective (heq'.trans (M.triangle a h).1.symm)
    have h₁ := M.corner_sameVertex a
    rw [href] at h₁
    exact M.loopless (M.face a) (h₁.symm.trans (M.corner_sameVertex (M.face a)).symm)

/-- The two cap corners account for a curvature deficit of ten relative
to degree six at every vertex. -/
theorem curvature_number : 6 * cycleCount M.rotation = Fintype.card A + 10 := by
  have he : 2 * cycleCount M.flip = Fintype.card A :=
    twice_cycleCount_of_degree_two M.flip
      (fun a => orbitDegree_of_pair M.flip (M.flip_ne a) (M.flip_cycle_iff a))
  have hf : 3 * cycleCount M.face = Fintype.card A + 1 :=
    thrice_cycleCount_of_one_degree_two M.face M.cap
      (orbitDegree_of_pair M.face M.cap_ne M.cap_cycle_iff) (fun a h =>
        orbitDegree_of_triple M.face (M.face_ne a) (M.triangle_second_ne h)
          (fun he => M.face_ne a (M.face.injective he)) (M.triangle_cycle_iff h))
  have hχ := M.spherical
  change cycleCount M.face + cycleCount M.flip + cycleCount M.rotation = _ at hχ
  omega

/-- A spherical labelled bigon has an interior vertex of degree between
two and five. This statement applies to the minimal map after lens excision. -/
theorem exists_low_degree_interior :
    ∃ c : A, M.Interior c ∧ 2 ≤ orbitDegree M.rotation (orbit M.rotation c) ∧
      orbitDegree M.rotation (orbit M.rotation c) ≤ 5 := by
  obtain ⟨c, ha, hb, hc⟩ := exists_low_degree_off_bigon M.rotation M.cap (M.face M.cap)
    (two_le_orbitDegree M.rotation M.cap (M.rotation_ne M.cap))
    (two_le_orbitDegree M.rotation (M.face M.cap) (M.rotation_ne (M.face M.cap)))
    M.curvature_number
  have hi : M.Interior c := (M.interior_iff c).mpr
    ⟨fun h => ha h.symm, fun h => hb h.symm⟩
  exact ⟨c, hi, two_le_orbitDegree M.rotation c (M.rotation_ne c), hc⟩

/-- In the representation of a rotation orbit by its cyclic list, the
same bounds hold on the length of the list. -/
theorem exists_short_interior_rotation :
    ∃ c : A, M.Interior c ∧ 2 ≤ (M.rotation.toList c).length ∧
      (M.rotation.toList c).length ≤ 5 := by
  obtain ⟨c, hc, hlow, hhigh⟩ := M.exists_low_degree_interior
  rw [← length_toList_eq_orbitDegree M.rotation c (M.rotation_ne c)] at hlow hhigh
  exact ⟨c, hc, hlow, hhigh⟩

end RamseyGroups.MultiplicationTables.LabelledMap
