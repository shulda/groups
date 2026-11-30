module

public import Groups.Development.Links
public import Mathlib.Data.List.Chain

@[expose] public section

namespace RamseyGroups

universe u v w w'

/-- The diagonal conditions lift through any label map into a reflexive,
symmetric relation. Distinct vertices of the polygon may carry equal labels. -/
theorem ShortCyclesHaveChords.comap_labels {X : Type u} {A : Type v}
    {R : X → X → Prop} (h : ShortCyclesHaveChords R) (hrefl : ∀ x, R x x)
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) (label : A → X) :
    ShortCyclesHaveChords (fun a b => R (label a) (label b)) where
  square _ _ _ _ _ ab bc cd da := h.square_diagonal hrefl hsymm ab bc cd da
  pentagon _ _ _ _ _ _ ab bc cd de ea := h.pentagon_diagonal hrefl ab bc cd de ea

namespace PolygonTriangulation

variable {A : Type u} {R : A → A → Prop}

/-- A polygon with three to five vertices can be split into triangular faces
using only permitted sides. -/
theorem of_short_polygon (h : ShortCyclesHaveChords R) (hrefl : ∀ x, R x x)
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) {a b : A} {middle : List A}
    (h₁ : 1 ≤ middle.length) (h₃ : middle.length ≤ 3)
    (hchain : (a :: (middle ++ [b])).IsChain R) (close : R b a) :
    Nonempty (PolygonTriangulation R a middle b) := by
  rcases middle with _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, tail⟩⟩⟩⟩
  · simp at h₁
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hchain
    exact ⟨.triangle hchain.1 hchain.2 (hsymm close)⟩
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hchain
    exact h.square_triangulation hrefl hsymm hchain.1 hchain.2.1 hchain.2.2 (hsymm close)
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hchain
    exact h.pentagon_triangulation hrefl hsymm hchain.1 hchain.2.1 hchain.2.2.1 hchain.2.2.2
      (hsymm close)
  · simp only [List.length_cons] at h₃
    omega

/-- Each face's vertices occur in the same order in the original polygon. -/
theorem face_sublist {a b : A} {middle : List A} (t : PolygonTriangulation R a middle b)
    {f : A × A × A} (hf : f ∈ t.faces) :
    [f.1, f.2.1, f.2.2].Sublist (a :: (middle ++ [b])) := by
  induction t with
  | edge h => simp [faces] at hf
  | @split a b c left right h l r hl hr =>
    simp only [faces, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | hf | hf
    · apply List.Sublist.cons_cons
      rw [List.append_assoc]
      exact (List.Sublist.cons_cons c (List.singleton_sublist.mpr (by simp))).trans
        (List.sublist_append_right left _)
    · exact (hl hf).trans (by
        apply List.Sublist.cons_cons
        rw [List.append_assoc]
        exact (List.Sublist.cons_cons c (List.nil_sublist (right ++ [b]))).append_left left)
    · exact (hr hf).trans (by
        rw [List.append_assoc]
        exact (List.sublist_append_right left _).cons a)

end PolygonTriangulation

namespace MultiplicationTables.ShellingIncidence

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X} {top bottom : X}

variable (D : T.ShellingIncidence top [bottom])

/-- Adjacency of spoke labels. It does not identify their geometric endpoints. -/
def LinkShares (a b : D.Dart) : Prop := T.SharesTable (T.dartLabel a.val) (T.dartLabel b.val)

theorem linkShare_of_mem {d a : D.Dart} (hi : 2 ≤ d.val.source) (ha : a ∈ D.linkSpokes d) :
    D.LinkShares a (D.vertexRotation a) := by
  have hh : 2 ≤ a.val.source := (D.linkSpokes_source ha) ▸ hi
  obtain ⟨h, _⟩ := D.linkDart_label a hh
  exact h

theorem linkSpokes_rotation_chain (d : D.Dart) :
    (D.linkSpokes d).IsChain (fun a b => D.vertexRotation a = b) := by
  classical
  rw [List.isChain_iff_getElem]
  intro i hi'
  let l := D.linkSpokes d
  have hilt : i + 1 < l.length := hi'
  have hit : i < l.length := Nat.lt_of_succ_lt hilt
  change D.vertexRotation (l[i]'hit) = l[i+1]'hilt
  have hmem : l[i] ∈ l := List.getElem_mem hit
  have he := D.linkSpokes_next hmem
  change l.next l[i] hmem = _ at he
  rw [List.next_getElem l (D.linkSpokes_nodup d) i hit] at he
  simpa only [Nat.mod_eq_of_lt hilt] using he.symm

theorem linkSpokes_rotation_close (d : D.Dart) (hne : D.linkSpokes d ≠ []) :
    D.vertexRotation ((D.linkSpokes d).getLast hne) = (D.linkSpokes d).head hne := by
  classical
  have hm := List.getLast_mem hne
  have he := D.linkSpokes_next hm
  change (D.linkSpokes d).next ((D.linkSpokes d).getLast hne) hm = _ at he
  rw [List.next_getLast_eq_head _ hne (D.linkSpokes_nodup d)] at he
  exact he.symm

theorem linkSpokes_chain (d : D.Dart) (hi : 2 ≤ d.val.source) :
    (D.linkSpokes d).IsChain D.LinkShares := by
  refine (D.linkSpokes_rotation_chain d).imp_of_mem_imp ?_
  intro a b ha _ he
  rw [← he]
  exact D.linkShare_of_mem hi ha

theorem linkSpokes_close (d : D.Dart) (hi : 2 ≤ d.val.source) (hne : D.linkSpokes d ≠ []) :
    D.LinkShares ((D.linkSpokes d).getLast hne) ((D.linkSpokes d).head hne) := by
  rw [← D.linkSpokes_rotation_close d hne]
  exact D.linkShare_of_mem hi (List.getLast_mem hne)

/-- A short link with at least three spokes can be filled by two fewer
triangles than its number of spokes, using the spoke indices as vertices. -/
theorem link_retriangulation (h : ShortCyclesHaveChords T.SharesTable) (d : D.Dart)
    (hi : 2 ≤ d.val.source) (h₃ : 3 ≤ (D.linkSpokes d).length)
    (h₅ : (D.linkSpokes d).length ≤ 5) :
    ∃ (a b : D.Dart) (middle : List D.Dart)
      (t : PolygonTriangulation D.LinkShares a middle b),
      D.linkSpokes d = a :: (middle ++ [b]) ∧ t.faces.length + 2 = (D.linkSpokes d).length := by
  let l := D.linkSpokes d
  change 3 ≤ l.length at h₃
  change l.length ≤ 5 at h₅
  have split : ∃ a b middle, l = a :: (middle ++ [b]) := by
    cases he : l with
    | nil => rw [he] at h₃; simp at h₃
    | cons a rest =>
      have hr : rest ≠ [] := by
        intro hnil
        rw [he, hnil] at h₃
        simp at h₃
      exact ⟨a, rest.getLast hr, rest.dropLast,
        (congrArg (a :: ·) (List.dropLast_append_getLast hr)).symm⟩
  obtain ⟨a, b, middle, he⟩ := split
  have len : l.length = middle.length + 2 := by
    simp only [he, List.length_cons, List.length_append, List.length_nil]
  have hne : D.linkSpokes d ≠ [] := by change l ≠ []; rw [he]; exact List.cons_ne_nil _ _
  have hclose := D.linkSpokes_close d hi hne
  have hba : D.LinkShares b a := by
    simpa [show D.linkSpokes d = a :: (middle ++ [b]) from he] using hclose
  have hc := D.linkSpokes_chain d hi
  rw [show D.linkSpokes d = a :: (middle ++ [b]) from he] at hc
  have hp : ShortCyclesHaveChords D.LinkShares :=
    h.comap_labels T.sharesTable_refl (fun {_ _} hs => hs.symm)
      (fun u : D.Dart => T.dartLabel u.val)
  obtain ⟨t⟩ := PolygonTriangulation.of_short_polygon hp
    (fun u => T.sharesTable_refl (T.dartLabel u.val))
    (fun {_ _} hs => MultiplicationTables.SharesTable.symm T hs)
    (by omega) (by omega) hc hba
  exact ⟨a, b, middle, t, he, by rw [t.faces_length]; exact len.symm⟩

/-- Label each replacement face by differences of the spoke labels. When the
actual link vertices are distinct, the same is true within each face. -/
theorem replacement_face_valid (h : T.TrianglesCovered) {a b : D.Dart} {middle : List D.Dart}
    (t : PolygonTriangulation D.LinkShares a middle b)
    (simple : ((a :: (middle ++ [b])).map (fun d => d.val.target)).Nodup)
    {f : D.Dart × D.Dart × D.Dart} (hf : f ∈ t.faces) :
    let s := t.face_sides hf
    [f.1.val.target, f.2.1.val.target, f.2.2.val.target].Nodup ∧
      T.ValidMul (T.difference s.1) (T.difference s.2.1) (T.difference s.2.2) :=
  by
    have hs := (t.face_sublist hf).map (fun d : D.Dart => d.val.target)
    exact ⟨simple.sublist hs,
      T.difference_triangle h (t.face_sides hf).1 (t.face_sides hf).2.1 (t.face_sides hf).2.2⟩

end MultiplicationTables.ShellingIncidence
end RamseyGroups
