module

public import Groups.Development.Retriangulation
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Tactic.Abel

@[expose] public section

namespace RamseyGroups.PolygonTriangulation

universe u

variable {V : Type u} {R : V → V → Prop}

/-- Oriented sides along an open path. -/
def pathDarts (a : V) : List V → V → Multiset (V × V)
  | [], b => {(a, b)}
  | x :: rest, b => {(a, x)} + pathDarts x rest b

theorem pathDarts_split (a c b : V) (left right : List V) :
    pathDarts a (left ++ c :: right) b = pathDarts a left c + pathDarts c right b := by
  induction left generalizing a with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, pathDarts, ih]
    abel

/-- Each triangular face contributes one instance of its three oriented sides. -/
def allFaceDarts {a b : V} {middle : List V} : PolygonTriangulation R a middle b →
    Multiset (V × V)
  | .edge _ => 0
  | @split _ _ a b c _ _ _ l r =>
    {(a, c)} + {(c, b)} + {(b, a)} + l.allFaceDarts + r.allFaceDarts

/-- Diagonals prescribed by the recursive splitting, including the closing
edge if the polygon has an interior triangular face. -/
def diagonalsWithClosing {a b : V} {middle : List V} : PolygonTriangulation R a middle b →
    Multiset (V × V)
  | .edge _ => 0
  | @split _ _ a b _ _ _ _ l r =>
    {(a, b)} + l.diagonalsWithClosing + r.diagonalsWithClosing

/-- Diagonals internal to the polygon, with one orientation for each occurrence. -/
def diagonals {a b : V} {middle : List V} : PolygonTriangulation R a middle b →
    Multiset (V × V)
  | .edge _ => 0
  | .split _ l r => l.diagonalsWithClosing + r.diagonalsWithClosing

/-- The orbits of two darts associated with each directed edge in a multiset. -/
def bothOrientations (edges : Multiset (V × V)) : Multiset (V × V) :=
  edges + edges.map Prod.swap

@[simp] theorem bothOrientations_zero : bothOrientations (0 : Multiset (V × V)) = 0 := by
  simp [bothOrientations]

theorem bothOrientations_add (a b : Multiset (V × V)) :
    bothOrientations (a + b) = bothOrientations a + bothOrientations b := by
  simp only [bothOrientations, Multiset.map_add]
  abel

theorem bothOrientations_singleton (a b : V) :
    bothOrientations ({(a, b)} : Multiset (V × V)) = {(a, b)} + {(b, a)} := rfl

/-- The oriented face sides agree with the polygon path up to opposing pairs
for the diagonals. Including the forward closing edge gives a formula that
also holds in the base case, where the polygon consists of one edge. -/
theorem allFaceDarts_add_closing {a b : V} {middle : List V}
    (t : PolygonTriangulation R a middle b) :
    t.allFaceDarts + {(a, b)} =
      pathDarts a middle b + bothOrientations t.diagonalsWithClosing := by
  induction t with
  | edge h => simp [allFaceDarts, pathDarts, diagonalsWithClosing]
  | @split a b c left right h l r hl hr =>
    simp only [allFaceDarts, pathDarts_split, diagonalsWithClosing,
      bothOrientations_add, bothOrientations_singleton]
    calc
      {(a, c)} + {(c, b)} + {(b, a)} + l.allFaceDarts + r.allFaceDarts + {(a, b)}
          = (l.allFaceDarts + {(a, c)}) + (r.allFaceDarts + {(c, b)}) +
            ({(a, b)} + {(b, a)}) := by abel
      _ = _ := by rw [hl, hr]; abel

/-- Retriangulation supplies exactly one dart for each oriented boundary side
and both darts for each interior diagonal. The statement counts multiplicities. -/
theorem face_darts_eq_boundary_add_diagonals {a b : V} {middle : List V}
    (t : PolygonTriangulation R a middle b) (h : middle ≠ []) :
    t.allFaceDarts = pathDarts a middle b + {(b, a)} + bothOrientations t.diagonals := by
  cases t with
  | edge hR => exact (h rfl).elim
  | @split a b c left right hR l r =>
    have he := (PolygonTriangulation.split hR l r).allFaceDarts_add_closing
    simp only [diagonalsWithClosing, bothOrientations_add, bothOrientations_singleton] at he
    apply add_right_cancel (b := ({(a, b)} : Multiset (V × V)))
    rw [he, diagonals, bothOrientations_add]
    abel

@[simp] theorem diagonalsWithClosing_card {a b : V} {middle : List V}
    (t : PolygonTriangulation R a middle b) :
    t.diagonalsWithClosing.card = middle.length := by
  induction t with
  | edge h => rfl
  | split h l r hl hr =>
    simp only [diagonalsWithClosing, Multiset.card_add, Multiset.card_singleton,
      List.length_append, List.length_cons, hl, hr]
    omega

theorem diagonals_card {a b : V} {middle : List V}
    (t : PolygonTriangulation R a middle b) (h : middle ≠ []) :
    t.diagonals.card + 1 = middle.length := by
  cases t with
  | edge hR => exact (h rfl).elim
  | split hR l r =>
    simp only [diagonals, Multiset.card_add, diagonalsWithClosing_card, List.length_append,
      List.length_cons]
    omega

end RamseyGroups.PolygonTriangulation
