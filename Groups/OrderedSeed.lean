module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
import Groups.FiniteSetRamsey

@[expose] public section

namespace RamseyGroups

universe u v w z

/-- Two increasing enumerations of a finite carrier with the same range coincide. -/
theorem eq_of_strictMono_of_range_eq {A : Type u} {C : Type w}
    [LinearOrder A] [LinearOrder C] [Fintype A] {f g : A → C}
    (hf : StrictMono f) (hg : StrictMono g) (h : Set.range f = Set.range g) : f = g := by
  let e := Fintype.orderIsoFinOfCardEq A rfl
  have hcomp : f ∘ e = g ∘ e :=
    ((hf.comp e.strictMono).range_inj_of_wellFoundedLT (hg.comp e.strictMono)).1 (by
      rwa [e.surjective.range_comp f, e.surjective.range_comp g])
  funext a
  obtain ⟨i, rfl⟩ := e.surjective a
  exact congrFun hcomp i

/-- The finite tuple Ramsey theorem in the form used for the base picture. -/
def FiniteTupleRamsey (K : Type z) (m n : Nat) : Prop :=
  ∃ N : Nat, ∀ colour : (Fin m → Fin N) → K,
    ∃ I : Finset (Fin N), n ≤ I.card ∧
      ∀ a b : Fin m → Fin N, StrictMono a → StrictMono b →
        (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → colour a = colour b

/-- Increasing tuples are the unique ordered enumerations of their ranges. -/
theorem finiteTupleRamsey (K : Type z) [Fintype K] [Nonempty K] (m n : ℕ) :
    FiniteTupleRamsey K m n := by
  classical
  obtain ⟨N, hN⟩ := finiteSetRamsey (K := K) m n
  refine ⟨N, fun colour => ?_⟩
  let col (S : Finset (Fin N)) : K :=
    if h : S.card = m then colour (S.orderEmbOfFin h) else Classical.choice inferInstance
  obtain ⟨U, _, hn, c, hc⟩ := hN (Fin N) Finset.univ (by simp) col
  have mono {a : Fin m → Fin N} (ha : StrictMono a) (hm : ∀ i, a i ∈ U) :
      colour a = c := by
    let S := Finset.univ.image a
    have hS : S.card = m := by
      rw [Finset.card_image_of_injective _ ha.injective, Finset.card_univ, Fintype.card_fin]
    have mem (i : Fin m) : a i ∈ S := Finset.mem_image_of_mem a (Finset.mem_univ i)
    have sub : S ⊆ U := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hm i
    rw [Finset.orderEmbOfFin_unique hS mem ha]
    simpa only [col, dite_eq_left hS] using hc S sub hS
  exact ⟨U, hn, fun _ _ ha hb haU hbU => (mono ha haU).trans (mono hb hbU).symm⟩

/-- Use all increasing placements into a sufficiently long chain as the base
picture. A colouring here is of the actual set of vertices of each mark. -/
theorem exists_ordered_ramsey_base {A : Type u} {B : Type v} {K : Type z}
    [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B] [Nonempty K]
    (marks : Set (A ↪ B)) (hmarks : ∀ p ∈ marks, StrictMono p)
    (h : FiniteTupleRamsey K (Fintype.card A) (Fintype.card B)) :
    ∃ N : Nat, (∃ j : B ↪ Fin N, StrictMono j) ∧
      ∀ colour : Set (Fin N) → K,
        ∃ j : B ↪ Fin N, StrictMono j ∧
          ∀ p ∈ marks, ∀ q ∈ marks,
            colour (Set.range (fun a => j (p a))) = colour (Set.range (fun a => j (q a))) := by
  classical
  obtain ⟨N, hN⟩ := h
  let eA := Fintype.orderIsoFinOfCardEq A rfl
  let eB := Fintype.orderIsoFinOfCardEq B rfl
  have hbase (colour : Set (Fin N) → K) :
      ∃ j : B ↪ Fin N, StrictMono j ∧
        ∀ p ∈ marks, ∀ q ∈ marks,
          colour (Set.range (fun a => j (p a))) = colour (Set.range (fun a => j (q a))) := by
    obtain ⟨I, hI, hcolour⟩ := hN (fun t => colour (Set.range t))
    obtain ⟨T, hTI, hT⟩ := Finset.exists_subset_card_eq hI
    let j₀ : B ↪o Fin N :=
      eB.symm.toOrderEmbedding.trans (T.orderEmbOfFin hT)
    let j : B ↪ Fin N := j₀.toEmbedding
    refine ⟨j, j₀.strictMono, ?_⟩
    intro p hp q hq
    have hmem (b : B) : j b ∈ I := hTI (T.orderEmbOfFin_mem hT (eB.symm b))
    let f : A → Fin N := fun a => j (p a)
    let g : A → Fin N := fun a => j (q a)
    have hmonoF : StrictMono (f ∘ eA) :=
      j₀.strictMono.comp ((hmarks p hp).comp eA.strictMono)
    have hmonoG : StrictMono (g ∘ eA) :=
      j₀.strictMono.comp ((hmarks q hq).comp eA.strictMono)
    have hsame : colour (Set.range (f ∘ eA)) = colour (Set.range (g ∘ eA)) :=
      hcolour (f ∘ eA) (g ∘ eA) hmonoF hmonoG
        (fun i => hmem (p (eA i))) (fun i => hmem (q (eA i)))
    rwa [eA.surjective.range_comp f, eA.surjective.range_comp g] at hsame
  obtain ⟨j, hj, _⟩ := hbase (fun _ => Classical.choice inferInstance)
  exact ⟨N, ⟨j, hj⟩, hbase⟩

/-- The order on the picture with the projection as its primary coordinate. -/
abbrev projectionOrder {P : Type v} {C : Type w} [LinearOrder P] [LinearOrder C]
    (π : P → C) : LinearOrder P :=
  LinearOrder.lift' (fun x => toLex (π x, x)) (by
    intro x y he
    exact congrArg (fun p : Lex (C × P) => (ofLex p).2) he)

/-- A chart whose projection increases also increases in the order obtained
by breaking ties arbitrarily within each projection fibre. -/
theorem strictMono_projectionOrder {B : Type u} {P : Type v} {C : Type w}
    [LinearOrder B] [LinearOrder P] [LinearOrder C] {π : P → C} {j : B → P}
    (h : StrictMono (π ∘ j)) : @StrictMono B P _ (projectionOrder π).toPreorder j := by
  intro b b' hbb'
  change toLex (π (j b), j b) < toLex (π (j b'), j b')
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (h hbb'))

end RamseyGroups
