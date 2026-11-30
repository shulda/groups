module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Combinatorics.HalesJewett

@[expose] public section

/-!
# Hales–Jewett lines of subgroup sections

Given a family of sections of a fixed group homomorphism, every combinatorial line
gives an injective homomorphism into a power. Its variable coordinates use the
identity, and its constant coordinates apply the corresponding section after the
profile. This is the map from an edge group into the centre of the amalgam.
-/

namespace RamseyGroups
namespace Transfer

variable {G D α I : Type*} [Group G] [Group D]

/-- A variable coordinate uses the identity and a fixed coordinate uses its section. -/
def lineCoordinate (p : G →* D) (s : α → D →* G) :
    Option α → G →* G
  | none => MonoidHom.id G
  | some a => (s a).comp p

def lineHom (line : Combinatorics.Line α I) (p : G →* D) (s : α → D →* G) :
    G →* (I → G) where
  toFun x i := lineCoordinate p s (line.idxFun i) x
  map_one' := funext fun i => map_one (lineCoordinate p s (line.idxFun i))
  map_mul' x y := funext fun i => map_mul (lineCoordinate p s (line.idxFun i)) x y

theorem lineHom_injective (line : Combinatorics.Line α I) (p : G →* D)
    (s : α → D →* G) : Function.Injective (lineHom line p s) := by
  intro x y heq
  obtain ⟨i, hi⟩ := line.proper
  have heq' : lineCoordinate p s (line.idxFun i) x =
      lineCoordinate p s (line.idxFun i) y := congrFun heq i
  simpa [hi, lineCoordinate] using heq'

theorem lineHom_mem_iff (line : Combinatorics.Line α I) (p : G →* D)
    (s : α → D →* G) (V : Subgroup G)
    (hV : ∀ a x, x ∈ V → s a (p x) ∈ V) (x : G) :
    (∀ i, lineHom line p s x i ∈ V) ↔ x ∈ V := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := line.proper
    simpa [lineHom, hi, lineCoordinate] using hx i
  · intro hx i
    cases hi : line.idxFun i with
    | none => simpa [lineHom, hi, lineCoordinate] using hx
    | some a => simpa [lineHom, hi, lineCoordinate] using hV a x hx

theorem map_lineHom (line : Combinatorics.Line α I) (p : G →* D)
    (s : α → D →* G) (hs : ∀ a x, p (s a x) = x) (x : G) (i : I) :
    p (lineHom line p s x i) = p x := by
  cases hi : line.idxFun i <;> simp [lineHom, hi, lineCoordinate, hs]

def wordHom (s : α → D →* G) (w : I → α) : D →* (I → G) where
  toFun x i := s (w i) x
  map_one' := funext fun i => map_one (s (w i))
  map_mul' x y := funext fun i => map_mul (s (w i)) x y

theorem lineHom_comp_section (line : Combinatorics.Line α I) (p : G →* D)
    (s : α → D →* G) (hs : ∀ a x, p (s a x) = x) (a : α) :
    (lineHom line p s).comp (s a) = wordHom s (line a) := by
  apply MonoidHom.ext
  intro x
  funext i
  cases hi : line.idxFun i <;> simp [lineHom, hi, lineCoordinate, wordHom, hs]

/-- Colouring subgroup copies in a fixed power yields a line on which the images
of all the given sections have the same colour. -/
theorem exists_mono_lineHom [Finite α] (p : G →* D) (s : α → D →* G)
    (hs : ∀ a x, p (s a x) = x) (κ : Type*) [Finite κ] :
    ∃ (I : Type) (_ : Fintype I), ∀ colour : Subgroup (I → G) → κ,
      ∃ (line : Combinatorics.Line α I) (c : κ),
        ∀ a, colour (((lineHom line p s).comp (s a)).range) = c := by
  obtain ⟨I, hI, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension α κ
  refine ⟨I, hI, ?_⟩
  intro colour
  obtain ⟨line, c, hc⟩ := H (fun w => colour (wordHom s w).range)
  refine ⟨line, c, ?_⟩
  intro a
  rw [lineHom_comp_section line p s hs]
  exact hc a

end Transfer
end RamseyGroups
