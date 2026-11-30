module

public import Groups.CosetSelection
public import Groups.PictureRamsey

@[expose] public section

namespace RamseyGroups

universe u v w z

/-- Override the shared colouring only on the private marks. -/
noncomputable def privateColour {M : Type u} {K : Type v}
    (privates : Set M) (shared localColour : M → K) (m : M) : K := by
  classical
  exact if m ∈ privates then localColour m else shared m

/-- Once shared colours are fixed, some class remains Ramsey for every
colouring of the private marks, provided each private mark occurs in at most
one class. -/
theorem exists_class_robust_on_private {I : Type u} {M : Type v} {K : Type w} {C : Type z}
    (marks : I → Set M) (classOf : I → C) (privates : Set M)
    (hprivate : ∀ ⦃i j m⦄, m ∈ privates → m ∈ marks i → m ∈ marks j → classOf i = classOf j)
    (hramsey : ∀ colour : M → K, ∃ i, MarksMonochromatic marks colour i)
    (shared : M → K) :
    ∃ c : C, ∀ localColour : M → K,
      ∃ i, classOf i = c ∧ MarksMonochromatic marks (privateColour privates shared localColour) i := by
  classical
  by_contra hn
  have hbad (c : C) : ∃ localColour : M → K,
      ∀ i, classOf i = c → ¬ MarksMonochromatic marks (privateColour privates shared localColour) i := by
    obtain ⟨colour, hc⟩ := not_forall.mp (not_exists.mp hn c)
    exact ⟨colour, fun i hi hs => hc ⟨i, hi, hs⟩⟩
  choose localColour hlocalColour using hbad
  let combined (m : M) : K :=
    if h : ∃ i, m ∈ marks i ∧ m ∈ privates then localColour (classOf (Classical.choose h)) m
    else shared m
  have hcombined {i : I} {m : M} (hm : m ∈ marks i) :
      combined m = privateColour privates shared (localColour (classOf i)) m := by
    by_cases hpriv : m ∈ privates
    · have h : ∃ j, m ∈ marks j ∧ m ∈ privates := ⟨i, hm, hpriv⟩
      have he := hprivate hpriv (Classical.choose_spec h).1 hm
      dsimp only [combined]
      rw [dite_eq_left h, he, privateColour, ite_eq_left hpriv]
    · have h : ¬ ∃ j, m ∈ marks j ∧ m ∈ privates := by
        rintro ⟨j, _, hc⟩
        exact hpriv hc
      dsimp only [combined]
      rw [dite_eq_right h, privateColour, ite_eq_right hpriv]
  obtain ⟨i, hi⟩ := hramsey combined
  apply hlocalColour (classOf i) i rfl
  intro x y hx hy
  exact (hcombined hx).symm.trans ((hi hx hy).trans (hcombined hy))

/-- The abstract partition selection lemma. Choose one class at each position
simultaneously for all shared colourings and arbitrary private colours at
the chosen position. -/
theorem exists_partition_selection {P I M K C W : Type*}
    [Fintype P] [Fintype C] [Fintype W] [Nonempty C] {m : Nat}
    (marks : I → Set M) (classOf : I → C) (privates : Set M)
    (hprivate : ∀ ⦃i j x⦄, x ∈ privates → x ∈ marks i → x ∈ marks j → classOf i = classOf j)
    (hramsey : ∀ colour : M → K, ∃ i, MarksMonochromatic marks colour i)
    (sharedAt : P → W → M → K)
    (hW : Fintype.card W ≤ 2 ^ m) (hP : Fintype.card C * m < Fintype.card P) :
    ∃ assign : P → C, ∀ (w : W) (localColour : P → M → K), ∃ p i,
      classOf i = assign p ∧
        MarksMonochromatic marks (privateColour privates (sharedAt p w) (localColour p)) i := by
  let accepts (p : P) (w : W) (c : C) : Prop :=
    ∀ localColour : M → K,
      ∃ i, classOf i = c ∧ MarksMonochromatic marks
        (privateColour privates (sharedAt p w) localColour) i
  obtain ⟨assign, ha⟩ := exists_class_selection accepts
    (fun p w => exists_class_robust_on_private marks classOf privates hprivate hramsey (sharedAt p w))
    hW hP
  refine ⟨assign, fun w localColour => ?_⟩
  obtain ⟨p, hp⟩ := ha w
  obtain ⟨i, hi, hmono⟩ := hp (localColour p)
  exact ⟨p, i, hi, hmono⟩

end RamseyGroups
