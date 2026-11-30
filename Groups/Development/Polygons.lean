module

public import Groups.Development.ShortCycles
public import Groups.Development.Tables

@[expose] public section

namespace RamseyGroups

universe u v w

/-- A triangulation of a polygon with vertices `a :: middle ++ [b]` and
closing side `ab`. A split divides the middle vertices into two consecutive
segments around a pivot, so the two subpolygons have disjoint interiors. -/
inductive PolygonTriangulation {X : Type u} (R : X → X → Prop) :
    X → List X → X → Type u
  | edge {a b} : R a b → PolygonTriangulation R a [] b
  | split {a b c} {left right} :
    R a b → PolygonTriangulation R a left c → PolygonTriangulation R c right b →
    PolygonTriangulation R a (left ++ c :: right) b

namespace PolygonTriangulation

variable {X : Type u} {R : X → X → Prop}

theorem closingSide {a b middle} : PolygonTriangulation R a middle b → R a b
  | .edge h => h
  | .split h _ _ => h

/-- The triangles introduced by the splits, with multiplicity. -/
def faces {a b middle} : PolygonTriangulation R a middle b → List (X × X × X)
  | .edge _ => []
  | @split _ _ a b c _ _ _ l r => (a, c, b) :: (l.faces ++ r.faces)

theorem faces_length {a b middle} (t : PolygonTriangulation R a middle b) :
    t.faces.length = middle.length := by
  induction t with
  | edge h => rfl
  | split h l r hl hr =>
    simp only [faces, List.length_cons, List.length_append, hl, hr]
    omega

theorem face_sides {a b middle} (t : PolygonTriangulation R a middle b)
    {f : X × X × X} (hf : f ∈ t.faces) :
    R f.1 f.2.1 ∧ R f.2.1 f.2.2 ∧ R f.1 f.2.2 := by
  induction t with
  | edge h => simp [faces] at hf
  | split h l r hl hr =>
    simp only [faces, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | hf | hf
    · exact ⟨l.closingSide, r.closingSide, h⟩
    · exact hl hf
    · exact hr hf

def triangle {a b c} (ab : R a b) (bc : R b c) (ac : R a c) :
    PolygonTriangulation R a [b] c :=
  .split (left := []) (right := []) ac (.edge ab) (.edge bc)

end PolygonTriangulation

namespace ShortCyclesHaveChords

variable {X : Type u} {R : X → X → Prop}

/-- Retriangulate any four-sided link using an allowed diagonal. -/
theorem square_triangulation (h : ShortCyclesHaveChords R)
    (hrefl : ∀ x, R x x) (hsymm : ∀ ⦃x y⦄, R x y → R y x)
    {a b c d : X} (ab : R a b) (bc : R b c) (cd : R c d) (ad : R a d) :
    Nonempty (PolygonTriangulation R a [b, c] d) := by
  rcases h.square_diagonal hrefl hsymm ab bc cd (hsymm ad) with ac | bd
  · exact ⟨.split (left := [b]) (right := []) ad (.triangle ab bc ac) (.edge cd)⟩
  · exact ⟨.split (left := []) (right := [c]) ad (.edge ab) (.triangle bc cd bd)⟩

/-- Retriangulate any five-sided link using allowed diagonals. -/
theorem pentagon_triangulation (h : ShortCyclesHaveChords R)
    (hrefl : ∀ x, R x x) (hsymm : ∀ ⦃x y⦄, R x y → R y x)
    {a b c d e : X} (ab : R a b) (bc : R b c) (cd : R c d) (de : R d e) (ae : R a e) :
    Nonempty (PolygonTriangulation R a [b, c, d] e) := by
  rcases h.pentagon_fan hrefl hsymm ab bc cd de (hsymm ae) with
    ⟨ac, ad⟩ | ⟨bd, be⟩ | ⟨ce, ca⟩ | ⟨da, db⟩ | ⟨eb, ec⟩
  · exact ⟨.split (left := [b, c]) (right := []) ae
      (.split (left := [b]) (right := []) ad (.triangle ab bc ac) (.edge cd)) (.edge de)⟩
  · exact ⟨.split (left := []) (right := [c, d]) ae (.edge ab)
      (.split (left := [c]) (right := []) be (.triangle bc cd bd) (.edge de))⟩
  · exact ⟨.split (left := [b]) (right := [d]) ae
      (.triangle ab bc (hsymm ca)) (.triangle cd de ce)⟩
  · exact ⟨.split (left := [b, c]) (right := []) ae
      (.split (left := []) (right := [c]) (hsymm da) (.edge ab) (.triangle bc cd (hsymm db)))
      (.edge de)⟩
  · exact ⟨.split (left := []) (right := [c, d]) ae (.edge ab)
      (.split (left := []) (right := [d]) (hsymm eb) (.edge bc) (.triangle cd de (hsymm ec)))⟩

end ShortCyclesHaveChords

namespace MultiplicationTables

/-- Label every replacement face by the differences of its spoke labels.
The resulting three labels satisfy a multiplication relation from a table. -/
theorem valid_face_differences {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)]
    {X : Type u} (T : MultiplicationTables ι G X) (h : T.TrianglesCovered)
    {a b middle} (t : PolygonTriangulation T.SharesTable a middle b)
    {f : X × X × X} (hf : f ∈ t.faces) :
    let sides := t.face_sides hf
    T.ValidMul (T.difference sides.1) (T.difference sides.2.1) (T.difference sides.2.2) :=
  T.difference_triangle h (t.face_sides hf).1 (t.face_sides hf).2.1 (t.face_sides hf).2.2

end MultiplicationTables
end RamseyGroups
