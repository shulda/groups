module

public import Std

@[expose] public section

namespace RamseyGroups

universe u v
/-- Absence of induced four- and five-cycles. The relation may be reflexive
because the inputs in these two clauses have distinct labels. -/
structure ShortCyclesHaveChords {X : Type u} (R : X → X → Prop) : Prop where
  square : ∀ a b c d, [a, b, c, d].Nodup →
    R a b → R b c → R c d → R d a → R a c ∨ R b d
  pentagon : ∀ a b c d e, [a, b, c, d, e].Nodup →
    R a b → R b c → R c d → R d e → R e a →
      R a c ∨ R b d ∨ R c e ∨ R d a ∨ R e b

namespace ShortCyclesHaveChords

variable {X : Type u} {R : X → X → Prop}

/-- Short-cycle chord conditions restrict to an induced subrelation. -/
theorem comap {A : Type v} (f : A → X) (hf : Function.Injective f)
    (h : ShortCyclesHaveChords R) : ShortCyclesHaveChords (fun x y => R (f x) (f y)) := by
  have mappedDistinct (l : List A) (hl : l.Nodup) : (l.map f).Nodup :=
    List.pairwise_map.mpr (hl.imp (fun ne eq => ne (hf eq)))
  constructor
  · intro a b c d distinct ab bc cd da
    exact h.square (f a) (f b) (f c) (f d)
      (mappedDistinct [a, b, c, d] distinct) ab bc cd da
  · intro a b c d e distinct ab bc cd de ea
    exact h.pentagon (f a) (f b) (f c) (f d) (f e)
      (mappedDistinct [a, b, c, d, e] distinct) ab bc cd de ea

/-- Repeated labels cause no obstruction to adding a diagonal in a link. -/
theorem square_diagonal (h : ShortCyclesHaveChords R) (hrefl : ∀ x, R x x)
    (hsymm : ∀ ⦃x y⦄, R x y → R y x)
    {a b c d : X} (ab : R a b) (bc : R b c) (cd : R c d) (da : R d a) :
    R a c ∨ R b d := by
  by_cases ac : R a c
  · exact Or.inl ac
  by_cases bd : R b d
  · exact Or.inr bd
  have nac : a ≠ c := fun p => ac (p ▸ hrefl a)
  have nbd : b ≠ d := fun p => bd (p ▸ hrefl b)
  have nab : a ≠ b := fun p => ac (p.symm ▸ bc)
  have nbc : b ≠ c := fun p => ac (p ▸ ab)
  have ncd : c ≠ d := fun p => bd (p ▸ bc)
  have nad : a ≠ d := fun p => ac (p.symm ▸ hsymm cd)
  have hdistinct : [a, b, c, d].Nodup := by
    simp [nab, nac, nad, nbc, nbd, ncd]
  exact h.square a b c d hdistinct ab bc cd da

/-- A pentagonal link also admits a diagonal when some labels coincide. -/
theorem pentagon_diagonal (h : ShortCyclesHaveChords R) (hrefl : ∀ x, R x x)
    {a b c d e : X} (ab : R a b) (bc : R b c) (cd : R c d) (de : R d e) (ea : R e a) :
    R a c ∨ R b d ∨ R c e ∨ R d a ∨ R e b := by
  by_cases ac : R a c
  · exact Or.inl ac
  by_cases bd : R b d
  · exact Or.inr (Or.inl bd)
  by_cases ce : R c e
  · exact Or.inr (Or.inr (Or.inl ce))
  by_cases da : R d a
  · exact Or.inr (Or.inr (Or.inr (Or.inl da)))
  by_cases eb : R e b
  · exact Or.inr (Or.inr (Or.inr (Or.inr eb)))
  have nac : a ≠ c := fun p => ac (p ▸ hrefl a)
  have nbd : b ≠ d := fun p => bd (p ▸ hrefl b)
  have nce : c ≠ e := fun p => ce (p ▸ hrefl c)
  have nad : a ≠ d := fun p => da (p ▸ hrefl a)
  have nbe : b ≠ e := fun p => eb (p ▸ hrefl b)
  have nab : a ≠ b := fun p => ac (p.symm ▸ bc)
  have nbc : b ≠ c := fun p => ac (p ▸ ab)
  have ncd : c ≠ d := fun p => bd (p ▸ bc)
  have nde : d ≠ e := fun p => ce (p ▸ cd)
  have nae : a ≠ e := fun p => da (p.symm ▸ de)
  have hdistinct : [a, b, c, d, e].Nodup := by
    simp [nab, nac, nad, nae, nbc, nbd, nbe, ncd, nce, nde]
  exact h.pentagon a b c d e hdistinct ab bc cd de ea

/-- The two diagonals of some fan triangulation of a pentagonal link are
allowed. This holds for repeated labels at distinct disk vertices. -/
theorem pentagon_fan (h : ShortCyclesHaveChords R)
    (hrefl : ∀ x, R x x) (hsymm : ∀ ⦃x y⦄, R x y → R y x)
    {a b c d e : X} (ab : R a b) (bc : R b c) (cd : R c d) (de : R d e) (ea : R e a) :
    (R a c ∧ R a d) ∨ (R b d ∧ R b e) ∨ (R c e ∧ R c a) ∨
      (R d a ∧ R d b) ∨ (R e b ∧ R e c) := by
  rcases h.pentagon_diagonal hrefl ab bc cd de ea with ac | bd | ce | da | eb
  · rcases h.square_diagonal hrefl hsymm ac cd de ea with ad | ce
    · exact Or.inl ⟨ac, ad⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ce, hsymm ac⟩))
  · rcases h.square_diagonal hrefl hsymm bd de ea ab with be | da
    · exact Or.inr (Or.inl ⟨bd, be⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨da, hsymm bd⟩)))
  · rcases h.square_diagonal hrefl hsymm ce ea ab bc with ca | eb
    · exact Or.inr (Or.inr (Or.inl ⟨ce, ca⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eb, hsymm ce⟩)))
  · rcases h.square_diagonal hrefl hsymm da ab bc cd with db | ac
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨da, db⟩)))
    · exact Or.inl ⟨ac, hsymm da⟩
  · rcases h.square_diagonal hrefl hsymm eb bc cd de with ec | bd
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eb, ec⟩)))
    · exact Or.inr (Or.inl ⟨bd, hsymm eb⟩)

end ShortCyclesHaveChords

private theorem six_mul_length_le_sum (degrees : List Nat)
    (h : ∀ d ∈ degrees, 6 ≤ d) : 6 * degrees.length ≤ degrees.sum := by
  induction degrees with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have hds := ih (fun e he => h e (by simp [he]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The cell counts of a triangulated disk with a bigon boundary force an
interior vertex of degree at most five. The boundary degrees count multiplicity. -/
theorem bigon_has_low_interior_degree (degrees : List Nat)
    (edges faces leftDegree rightDegree : Nat)
    (euler : degrees.length + 2 + faces = edges + 1)
    (faceCount : 3 * faces + 2 = 2 * edges)
    (degreeSum : degrees.sum + leftDegree + rightDegree = 2 * edges)
    (leftBound : 2 ≤ leftDegree) (rightBound : 2 ≤ rightDegree) :
    ∃ d ∈ degrees, d ≤ 5 := by
  apply Classical.byContradiction
  intro h
  have lowerBound : ∀ d ∈ degrees, 6 ≤ d := by
    intro d hd
    by_cases small : d ≤ 5
    · exact False.elim (h ⟨d, hd, small⟩)
    · omega
  have hsum := six_mul_length_le_sum degrees lowerBound
  omega

end RamseyGroups
