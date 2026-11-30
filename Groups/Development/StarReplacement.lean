module

public import Groups.Development.LabelledMapReduction
public import Groups.Development.StarReplacementTriangle
public import Groups.Development.StarReplacementSquare
public import Groups.Development.StarReplacementPentagon

@[expose] public section

namespace RamseyGroups.MultiplicationTables.LabelledMap

open PermutationEuler

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}

/-- Every short simple interior star can be replaced by a filling of
its link, decreasing the face count by two. -/
theorem starReplacement (hshort : ShortCyclesHaveChords T.SharesTable)
    (htri : T.TrianglesCovered) : StarReplacement T := by
  intro A _ _ M d hd hlo hhi hsimple _ _ _ _ _ _
  suffices ∃ (B : Type u) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
      cycleCount N.face + 2 = cycleCount M.face by
    obtain ⟨B, fin, dec, N, he⟩ := this
    exact ⟨B, fin, dec, N, by omega⟩
  have hlen : (M.linkSpokes d).length = 3 ∨ (M.linkSpokes d).length = 4 ∨
      (M.linkSpokes d).length = 5 := by omega
  rcases hlen with h | h | h
  · exact M.smaller_of_triangular_link htri hd h
  · exact M.smaller_of_quadrilateral_link hshort htri hd h hsimple
  · exact M.smaller_of_pentagonal_link hshort htri hd h hsimple

/-- Injectivity of the generators for covered tables with no induced
squares or pentagons. -/
theorem generator_injective (hshort : ShortCyclesHaveChords T.SharesTable)
    (htri : T.TrianglesCovered) : Function.Injective T.generator :=
  generator_injective_of_star_replacement hshort htri (starReplacement hshort htri)

end RamseyGroups.MultiplicationTables.LabelledMap
