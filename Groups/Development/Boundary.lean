module

public import Groups.Development.Shellings
public import Mathlib.Data.List.InsertIdx

public section

namespace RamseyGroups

/-- Number the vertices used by the lower path of a shelling. The two endpoints
are numbered zero and one. The list records the vertices strictly between them. -/
structure BoundaryPlacement (vertexCount wordLength : Nat) where
  inner : List Nat
  length_eq : inner.length + 1 = wordLength
  distinct : (0 :: inner ++ [1]).Nodup
  bounded : ∀ n ∈ 0 :: inner ++ [1], n < vertexCount

namespace BoundaryPlacement

variable {vertexCount wordLength : Nat}

def vertices (p : BoundaryPlacement vertexCount wordLength) : List Nat :=
  0 :: p.inner ++ [1]

theorem vertices_length (p : BoundaryPlacement vertexCount wordLength) :
    p.vertices.length = wordLength + 1 := by
  simp [vertices, ← p.length_eq, Nat.add_comm]

/-- The vertex at a position on the boundary, as an index in the whole diagram. -/
def vertex (p : BoundaryPlacement vertexCount wordLength) (i : Fin (wordLength + 1)) :
    Fin vertexCount :=
  let pos : Fin p.vertices.length := i.cast p.vertices_length.symm
  ⟨p.vertices.get pos, p.bounded _ (List.get_mem _ _)⟩

theorem vertex_injective (p : BoundaryPlacement vertexCount wordLength) :
    Function.Injective p.vertex := by
  intro i j h
  apply Fin.ext
  exact List.Nodup.eq_of_getElem_eq (xs := p.vertices) p.distinct
    (by simpa only [vertices_length] using i.isLt)
    (by simpa only [vertices_length] using j.isLt)
    (congrArg Fin.val h)

private theorem insertIdx_append_of_le {α : Type*} (l tail : List α) (a : α)
    {i : Nat} (hi : i ≤ l.length) :
    (l ++ tail).insertIdx i a = l.insertIdx i a ++ tail := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hi
      simp only [List.cons_append, List.insertIdx_succ_cons, ih l hi]

/-- The oriented lower edge at the position of a letter. -/
@[expose]
def edge {X : Type*} {word : List X} (p : BoundaryPlacement vertexCount word.length)
    (i : Fin word.length) : Fin vertexCount × X × Fin vertexCount :=
  (p.vertex ⟨i.val, by have := i.isLt; omega⟩, word[i],
    p.vertex ⟨i.val + 1, by have := i.isLt; omega⟩)

theorem edge_source_injective {X : Type*} {word : List X}
    (p : BoundaryPlacement vertexCount word.length) :
    Function.Injective (fun i => (p.edge i).1) := by
  intro i j h
  have e := p.vertex_injective h
  exact Fin.ext (congrArg (fun k : Fin (word.length + 1) => k.val) e)

theorem consecutive_edges_meet {X : Type*} {word : List X}
    (p : BoundaryPlacement vertexCount word.length)
    (i : Nat) (hi : i + 1 < word.length) :
    (p.edge ⟨i, by omega⟩).2.2 = (p.edge ⟨i + 1, hi⟩).1 := rfl

/-- Inserting a fresh vertex between the endpoints of an existing lower edge. -/
def expand (p : BoundaryPlacement vertexCount wordLength) (i : Nat) (hi : i < wordLength) :
    BoundaryPlacement (vertexCount + 1) (wordLength + 1) := by
  have hlen := p.length_eq
  have hins : i ≤ p.inner.length := by omega
  have hfull :
      0 :: p.inner.insertIdx i vertexCount ++ [1] =
        p.vertices.insertIdx (i + 1) vertexCount := by
    change 0 :: p.inner.insertIdx i vertexCount ++ [1] =
      (0 :: (p.inner ++ [1])).insertIdx (i + 1) vertexCount
    rw [List.insertIdx_succ_cons, insertIdx_append_of_le _ _ _ hins]
    rfl
  have hinsert : i + 1 ≤ p.vertices.length := by rw [p.vertices_length]; omega
  have hperm := List.perm_insertIdx vertexCount p.vertices hinsert
  have hfresh : vertexCount ∉ p.vertices := fun h => (Nat.lt_irrefl _) (p.bounded _ h)
  refine
    { inner := p.inner.insertIdx i vertexCount
      length_eq := ?_
      distinct := ?_
      bounded := ?_ }
  · rw [List.length_insertIdx_of_le_length hins, p.length_eq]
  · rw [hfull, hperm.nodup_iff]
    exact List.nodup_cons.mpr ⟨hfresh, p.distinct⟩
  · intro j hj
    rw [hfull, hperm.mem_iff, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (p.bounded _ hj)

/-- Deleting the middle vertex of two consecutive lower edges. Its index
in the whole diagram is retained. -/
def contract (p : BoundaryPlacement vertexCount wordLength) (i : Nat)
    (hi : i + 1 < wordLength) : BoundaryPlacement vertexCount (wordLength - 1) := by
  have hlen := p.length_eq
  have hins : i < p.inner.length := by omega
  have hfull :
      0 :: p.inner.eraseIdx i ++ [1] = p.vertices.eraseIdx (i + 1) := by
    change 0 :: p.inner.eraseIdx i ++ [1] = (0 :: (p.inner ++ [1])).eraseIdx (i + 1)
    rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_lt_length hins]
    rfl
  refine
    { inner := p.inner.eraseIdx i
      length_eq := ?_
      distinct := ?_
      bounded := ?_ }
  · have herase := List.length_eraseIdx_add_one hins
    omega
  · rw [hfull]
    exact p.distinct.eraseIdx _
  · intro j hj
    rw [hfull] at hj
    exact p.bounded _ (List.mem_of_mem_eraseIdx hj)

theorem expand_vertices (p : BoundaryPlacement vertexCount wordLength)
    (i : Nat) (hi : i < wordLength) :
    (p.expand i hi).vertices = p.vertices.insertIdx (i + 1) vertexCount := by
  have hlen := p.length_eq
  change 0 :: p.inner.insertIdx i vertexCount ++ [1] =
    (0 :: (p.inner ++ [1])).insertIdx (i + 1) vertexCount
  rw [List.insertIdx_succ_cons, insertIdx_append_of_le _ _ _ (by omega)]
  rfl

theorem contract_vertices (p : BoundaryPlacement vertexCount wordLength)
    (i : Nat) (hi : i + 1 < wordLength) :
    (p.contract i hi).vertices = p.vertices.eraseIdx (i + 1) := by
  have hlen := p.length_eq
  change 0 :: p.inner.eraseIdx i ++ [1] = (0 :: (p.inner ++ [1])).eraseIdx (i + 1)
  rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_lt_length (by omega)]
  rfl

/-- The endpoints of one lower edge and the fresh vertex of an expansion are
three different vertices of the enlarged diagram. -/
theorem expand_triangle_distinct (p : BoundaryPlacement vertexCount wordLength)
    (i : Nat) (hi : i < wordLength) :
    [(p.vertex ⟨i, by omega⟩).val, vertexCount, (p.vertex ⟨i + 1, by omega⟩).val].Nodup := by
  have hleft := (p.vertex ⟨i, by omega⟩).isLt
  have hright := (p.vertex ⟨i + 1, by omega⟩).isLt
  have hl : (p.vertex ⟨i, by omega⟩).val ≠ vertexCount := by omega
  have hr : vertexCount ≠ (p.vertex ⟨i + 1, by omega⟩).val := by omega
  have hd : (p.vertex ⟨i, by omega⟩).val ≠ (p.vertex ⟨i + 1, by omega⟩).val := by
    intro heq
    have xpos := congrArg Fin.val (p.vertex_injective (Fin.ext heq))
    simp at xpos
  simp [hl, hr, hd]

/-- Two consecutive lower edges meet at a vertex distinct from both endpoints. -/
theorem contract_triangle_distinct (p : BoundaryPlacement vertexCount wordLength)
    (i : Nat) (hi : i + 1 < wordLength) :
    [(p.vertex ⟨i, by omega⟩).val, (p.vertex ⟨i + 1, by omega⟩).val,
      (p.vertex ⟨i + 2, by omega⟩).val].Nodup := by
  have h (a b : Fin (wordLength + 1)) (hne : a ≠ b) : (p.vertex a).val ≠ (p.vertex b).val :=
    fun e => hne (p.vertex_injective (Fin.ext e))
  simp [h _ _ (by simp : (⟨i, by omega⟩ : Fin (wordLength + 1)) ≠ ⟨i + 1, by omega⟩),
    h _ _ (by simp : (⟨i, by omega⟩ : Fin (wordLength + 1)) ≠ ⟨i + 2, by omega⟩),
    h _ _ (by simp : (⟨i + 1, by omega⟩ : Fin (wordLength + 1)) ≠ ⟨i + 2, by omega⟩)]

end BoundaryPlacement

namespace MultiplicationTables.TriangleShelling

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}

/-- Successive attachments in a shelling give a simple lower path at every stage,
with the fixed boundary endpoints. Expansion allocates the next unused number. -/
def boundaryPlacement {top path} (s : T.TriangleShelling top path) :
    BoundaryPlacement s.vertexCount path.length := by
  cases s with
  | initial =>
    exact ⟨[], rfl, by simp, by simp [vertexCount]⟩
  | expand before after i a b s =>
    have old := boundaryPlacement s
    have hpos : before.length < (before ++ [T.entry i (a * b)] ++ after).length := by simp
    simpa only [vertexCount, List.length_append, List.length_cons, List.length_nil,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using old.expand before.length hpos
  | contract before after i a b s =>
    have old := boundaryPlacement s
    have hlen : (before ++ [T.entry i a, T.entry i b] ++ after).length - 1 =
        (before ++ [T.entry i (a * b)] ++ after).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hpos : before.length + 1 <
        (before ++ [T.entry i a, T.entry i b] ++ after).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    simpa only [vertexCount, hlen] using old.contract before.length hpos

termination_by structural s

end MultiplicationTables.TriangleShelling
end RamseyGroups
