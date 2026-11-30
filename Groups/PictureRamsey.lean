module

public import Mathlib.Data.Set.Basic

@[expose] public section

namespace RamseyGroups

universe u v w z

/-- A chart property stating that its designated marks all have the same colour. -/
def MarksMonochromatic {I : Type u} {M : Type v} {K : Type w}
    (marks : I → Set M) (colour : M → K) (i : I) : Prop :=
  ∀ ⦃x y⦄, x ∈ marks i → y ∈ marks i → colour x = colour y

/-- A Ramsey family has a Ramsey class if each mark belongs only to charts
in a single class. Each bad colouring of a class could otherwise be combined
into a bad colouring of the whole family. -/
theorem exists_ramsey_class {I : Type u} {M : Type v} {K : Type w} {L : Type z}
    [Nonempty K] (marks : I → Set M) (classOf : I → L)
    (hcompatible : ∀ ⦃i j m⦄, m ∈ marks i → m ∈ marks j → classOf i = classOf j)
    (hramsey : ∀ colour : M → K, ∃ i, MarksMonochromatic marks colour i) :
    ∃ l : L, ∀ colour : M → K, ∃ i, classOf i = l ∧ MarksMonochromatic marks colour i := by
  classical
  by_contra hnone
  have hbad (l : L) : ∃ colour : M → K,
      ∀ i, classOf i = l → ¬ MarksMonochromatic marks colour i := by
    have hex : ¬ ∀ colour : M → K,
        ∃ i, classOf i = l ∧ MarksMonochromatic marks colour i :=
      fun h => hnone ⟨l, h⟩
    obtain ⟨colour, hcolour⟩ := not_forall.mp hex
    exact ⟨colour, fun i hi hs => hcolour ⟨i, hi, hs⟩⟩
  choose colour hcolour using hbad
  let combined (m : M) : K :=
    if h : ∃ i, m ∈ marks i then colour (classOf (Classical.choose h)) m
    else Classical.choice inferInstance
  have hcombined {i : I} {m : M} (hm : m ∈ marks i) :
      combined m = colour (classOf i) m := by
    have h : ∃ j, m ∈ marks j := ⟨i, hm⟩
    dsimp only [combined]
    rw [dite_eq_left h, hcompatible (Classical.choose_spec h) hm]
  obtain ⟨i, hi⟩ := hramsey combined
  apply hcolour (classOf i) i rfl
  intro x y hx hy
  exact (hcombined hx).symm.trans ((hi hx hy).trans (hcombined hy))

end RamseyGroups
