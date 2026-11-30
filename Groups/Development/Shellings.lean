module

public import Groups.Development.Words

@[expose] public section

namespace RamseyGroups.MultiplicationTables

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable (T : MultiplicationTables ι G X)

/-- The history of attaching triangles starting from one edge. The fixed edge
has label `top`. The current path has the word of labels in the index.
An expansion attaches along one side and introduces a new vertex. A contraction
attaches along two consecutive sides and introduces one edge. -/
inductive TriangleShelling (top : X) : List X → Type (max u v w)
  | initial : TriangleShelling top [top]
  | expand (before after : List X) (i : ι) (a b : G i) :
      TriangleShelling top (before ++ [T.entry i (a * b)] ++ after) →
      TriangleShelling top (before ++ [T.entry i a, T.entry i b] ++ after)
  | contract (before after : List X) (i : ι) (a b : G i) :
      TriangleShelling top (before ++ [T.entry i a, T.entry i b] ++ after) →
      TriangleShelling top (before ++ [T.entry i (a * b)] ++ after)

namespace TriangleShelling

variable {T}

def vertexCount {top path} : T.TriangleShelling top path → Nat
  | .initial => 2
  | .expand _ _ _ _ _ s => s.vertexCount + 1
  | .contract _ _ _ _ _ s => s.vertexCount

def edgeCount {top path} : T.TriangleShelling top path → Nat
  | .initial => 1
  | .expand _ _ _ _ _ s => s.edgeCount + 2
  | .contract _ _ _ _ _ s => s.edgeCount + 1

def faceCount {top path} : T.TriangleShelling top path → Nat
  | .initial => 0
  | .expand _ _ _ _ _ s | .contract _ _ _ _ _ s => s.faceCount + 1

theorem euler {top path} (s : T.TriangleShelling top path) :
    s.vertexCount + s.faceCount = s.edgeCount + 1 := by
  induction s with
  | initial => rfl
  | expand before after i a b s ih | contract before after i a b s ih =>
    simp only [vertexCount, edgeCount, faceCount]
    omega

theorem count_triangle_sides {top path} (s : T.TriangleShelling top path) :
    3 * s.faceCount + 1 + path.length = 2 * s.edgeCount := by
  induction s with
  | initial => rfl
  | expand before after i a b s ih | contract before after i a b s ih =>
    simp only [edgeCount, faceCount, List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem path_ne_nil {top path} (s : T.TriangleShelling top path) : path ≠ [] := by
  cases s <;> simp

theorem bigon_counts {top bottom} (s : T.TriangleShelling top [bottom]) :
    s.vertexCount + s.faceCount = s.edgeCount + 1 ∧
      3 * s.faceCount + 2 = 2 * s.edgeCount :=
  ⟨s.euler, by simpa using s.count_triangle_sides⟩

end TriangleShelling

/-- A rewrite sequence can be carried out as successive triangle attachments. -/
theorem triangleShelling_of_rewrites {top : X} {path : List X}
    (chain : Relation.EqvGen T.WordStep [top] path) :
    Nonempty (T.TriangleShelling top path) := by
  rw [← Relation.EqvGen.reflTransGen_symmGen] at chain
  induction chain with
  | refl => exact ⟨.initial⟩
  | tail _ move ih =>
    obtain ⟨s⟩ := ih
    rcases move with move | move
    · cases move with
      | multiply before after i a b => exact ⟨.contract before after i a b s⟩
    · cases move with
      | multiply before after i a b => exact ⟨.expand before after i a b s⟩

/-- Equality of presented generators gives a shelling with a single edge at
each of the top and bottom of the completed boundary. -/
theorem triangleShelling_of_generator_eq {top bottom : X}
    (h : T.generator top = T.generator bottom) :
    Nonempty (T.TriangleShelling top [bottom]) :=
  T.triangleShelling_of_rewrites (T.rewrites_of_generator_eq h)

end RamseyGroups.MultiplicationTables
