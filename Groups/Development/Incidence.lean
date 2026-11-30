module

public import Groups.Development.Shellings
public import Groups.Development.ShortCycles
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace RamseyGroups

universe u v w

/-- An edge identifier with oriented endpoints and a label. Identifiers distinguish
parallel edges. -/
structure DiagramEdge (X : Type u) where
  id : Nat
  source : Nat
  target : Nat
  label : X

/-- A directed path indexed by its endpoints and its ordered word of labels. -/
inductive DiagramPath (X : Type u) : Nat → Nat → List X → Type u
  | nil (x : Nat) : DiagramPath X x x []
  | cons (e : DiagramEdge X) {y : Nat} {word : List X} :
      DiagramPath X e.target y word → DiagramPath X e.source y (e.label :: word)

namespace DiagramPath

variable {X : Type u}

def edges {x y : Nat} {word : List X} : DiagramPath X x y word → List (DiagramEdge X)
  | .nil _ => []
  | .cons e p => e :: p.edges

theorem labels {x y : Nat} {word : List X} (p : DiagramPath X x y word) :
    p.edges.map DiagramEdge.label = word := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [edges, List.map_cons, ih]

def append {x y z : Nat} {first last : List X}
    (p : DiagramPath X x y first) (q : DiagramPath X y z last) :
    DiagramPath X x z (first ++ last) :=
  match p with
  | .nil _ => q
  | .cons e p => .cons e (append p q)

theorem edges_append {x y z : Nat} {first last : List X}
    (p : DiagramPath X x y first) (q : DiagramPath X y z last) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [append, edges, List.cons_append, ih]

/-- Cutting a path at a specified position of its word gives consecutive paths
with exactly the original edge occurrences. -/
theorem exists_split {x y : Nat} {first last : List X}
    (p : DiagramPath X x y (first ++ last)) :
    ∃ (z : Nat) (left : DiagramPath X x z first) (right : DiagramPath X z y last),
      p.edges = left.edges ++ right.edges := by
  induction first generalizing x with
  | nil => exact ⟨x, .nil x, p, rfl⟩
  | cons a first ih =>
    cases p with
    | cons e p =>
      obtain ⟨z, left, right, h⟩ := ih p
      exact ⟨z, .cons e left, right, congrArg (e :: ·) h⟩

private theorem nil_endpoints {x y : Nat} (p : DiagramPath X x y []) : x = y := by
  cases p
  rfl

private theorem nil_edges {x y : Nat} (p : DiagramPath X x y []) : p.edges = [] := by
  cases p
  rfl

/-- Identify a single-edge path by its underlying edge. -/
theorem exists_singleton {x y : Nat} {label : X} (p : DiagramPath X x y [label]) :
    ∃ e : DiagramEdge X, e.source = x ∧ e.target = y ∧
      e.label = label ∧ p.edges = [e] := by
  cases p with
  | cons e p =>
    exact ⟨e, rfl, nil_endpoints p, rfl, congrArg (e :: ·) (nil_edges p)⟩

def single (e : DiagramEdge X) :
    DiagramPath X e.source e.target [e.label] :=
  .cons e (.nil e.target)

theorem source_mem {x y : Nat} {word : List X} (p : DiagramPath X x y word) :
    x ∈ p.edges.map DiagramEdge.source ++ [y] := by
  cases p <;> simp [edges]

theorem exists_split_single {x y : Nat} {before after : List X} {label : X}
    (p : DiagramPath X x y (before ++ [label] ++ after)) :
    ∃ (e : DiagramEdge X) (left : DiagramPath X x e.source before)
      (right : DiagramPath X e.target y after), e.label = label ∧
        p.edges = left.edges ++ [e] ++ right.edges := by
  obtain ⟨mid, step, right, hr⟩ := p.exists_split
  obtain ⟨start, left, one, hl⟩ := step.exists_split
  obtain ⟨e, hs, ht, label_eq, he⟩ := one.exists_singleton
  subst start
  subst mid
  exact ⟨e, left, right, label_eq, hr.trans (congrArg (· ++ right.edges) (hl.trans
    (congrArg (left.edges ++ ·) he)))⟩

theorem exists_split_pair {x y : Nat} {before after : List X} {a b : X}
    (p : DiagramPath X x y (before ++ [a, b] ++ after)) :
    ∃ (e f : DiagramEdge X) (left : DiagramPath X x e.source before)
      (right : DiagramPath X f.target y after), e.label = a ∧ f.label = b ∧
        e.target = f.source ∧ p.edges = left.edges ++ [e, f] ++ right.edges := by
  obtain ⟨mid, step, right, hr⟩ := p.exists_split
  obtain ⟨start, left, two, hl⟩ := step.exists_split
  obtain ⟨middle, one, two, hpair⟩ := two.exists_split (first := [a]) (last := [b])
  obtain ⟨e, hs, ht, ha, he⟩ := one.exists_singleton
  obtain ⟨f, hs', ht', hb, hf⟩ := two.exists_singleton
  subst start
  subst mid
  subst middle
  exact ⟨e, f, left, right, ha, hb, hs'.symm, by rw [hr, hl, hpair, he, hf]; rfl⟩

end DiagramPath
namespace MultiplicationTables

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable (T : MultiplicationTables ι G X)

/-- A face with edges from the two-letter side and from the product side.
The orientation records which side was replaced in the lower path. -/
structure DiagramTriangle where
  left : DiagramEdge X
  right : DiagramEdge X
  diagonal : DiagramEdge X
  joins : left.target = right.source
  sameSource : left.source = diagonal.source
  sameTarget : right.target = diagonal.target
  distinct : [left.source, left.target, right.target].Nodup
  valid : T.ValidMul left.label right.label diagonal.label
  expansion : Bool

namespace DiagramTriangle

variable {T}

def forward (f : T.DiagramTriangle) : List (DiagramEdge X) :=
  if f.expansion then [f.diagonal] else [f.left, f.right]

def backward (f : T.DiagramTriangle) : List (DiagramEdge X) :=
  if f.expansion then [f.left, f.right] else [f.diagonal]

def edges (f : T.DiagramTriangle) : List (DiagramEdge X) := [f.left, f.right, f.diagonal]

theorem edges_perm_orientations (f : T.DiagramTriangle) :
    f.edges.Perm (f.forward ++ f.backward) := by
  cases h : f.expansion
  · simp [edges, forward, backward, h]
  · simpa [edges, forward, backward, h] using
      (List.perm_append_comm (l₁ := [f.left, f.right]) (l₂ := [f.diagonal]))

/-- Every endpoint of any edge of a triangular face is also an endpoint of a
different edge of that face. -/
theorem other_incident_edge (f : T.DiagramTriangle) {e : DiagramEdge X} {v : Nat}
    (he : e ∈ f.edges) (hv : v ∈ [e.source, e.target]) :
    ∃ e' ∈ f.edges, e ≠ e' ∧ v ∈ [e'.source, e'.target] := by
  have n₁ : f.left.source ≠ f.left.target :=
    fun h => (List.nodup_cons.mp f.distinct).1 (by simp [h])
  have n₃ : f.left.target ≠ f.right.target := by simpa using
    (List.nodup_cons.mp (List.nodup_cons.mp f.distinct).2).1
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rcases (show v = f.left.source ∨ v = f.left.target by simpa using hv) with rfl | rfl
    · refine ⟨f.diagonal, by simp [edges], ?_, by simp [f.sameSource]⟩
      intro h; exact n₃ ((congrArg DiagramEdge.target h).trans f.sameTarget.symm)
    · refine ⟨f.right, by simp [edges], ?_, by simp [← f.joins]⟩
      intro h; exact n₁ ((congrArg DiagramEdge.source h).trans f.joins.symm)
  · rcases (show v = f.right.source ∨ v = f.right.target by simpa using hv) with rfl | rfl
    · refine ⟨f.left, by simp [edges], ?_, by simp [f.joins]⟩
      intro h; exact n₁ ((congrArg DiagramEdge.source h).symm.trans f.joins.symm)
    · refine ⟨f.diagonal, by simp [edges], ?_, by simp [f.sameTarget]⟩
      intro h; exact n₁ (f.sameSource.trans ((congrArg DiagramEdge.source h).symm.trans f.joins.symm))
  · rcases (show v = f.diagonal.source ∨ v = f.diagonal.target by simpa using hv) with rfl | rfl
    · refine ⟨f.left, by simp [edges], ?_, by simp [f.sameSource]⟩
      intro h; exact n₃ ((congrArg DiagramEdge.target h).symm.trans f.sameTarget.symm)
    · refine ⟨f.right, by simp [edges], ?_, by simp [f.sameTarget]⟩
      intro h; exact n₁ (f.sameSource.trans ((congrArg DiagramEdge.source h).trans f.joins.symm))

end DiagramTriangle

/-- Incidence data for a shelling, including its distinguished upper edge and
the current lower path. Each edge occurs once in each orientation when the
boundary is counted as a face. -/
structure ShellingIncidence (top : X) (path : List X) where
  vertexCount : Nat
  edges : List (DiagramEdge X)
  faces : List T.DiagramTriangle
  lower : DiagramPath X 0 1 path
  topEdge : DiagramEdge X
  topEndpts : topEdge.source = 0 ∧ topEdge.target = 1 ∧ topEdge.label = top
  idsDistinct : (edges.map DiagramEdge.id).Nodup
  idBound : ∀ e ∈ edges, e.id < edges.length
  endpointsBound : ∀ e ∈ edges, e.source < vertexCount ∧ e.target < vertexCount
  verticesCovered : ∀ v < vertexCount, ∃ e ∈ edges, v = e.source ∨ v = e.target
  lowerSimple : (lower.edges.map DiagramEdge.source ++ [1]).Nodup
  forwardIncidence : (faces.flatMap DiagramTriangle.forward ++ lower.edges).Perm edges
  backwardIncidence : (faces.flatMap DiagramTriangle.backward ++ [topEdge]).Perm edges
  edgeBirthOrder : ∀ f ∈ faces, ∀ e ∈ f.forward, ∀ e' ∈ f.backward, e.id < e'.id
  faceEdges_injective : ∀ ⦃f g : T.DiagramTriangle⦄, f ∈ faces → g ∈ faces →
    (∀ e, e ∈ f.edges ↔ e ∈ g.edges) → f = g

namespace ShellingIncidence

variable {T} {top : X} {path : List X}

theorem lower_mem (D : T.ShellingIncidence top path) {e : DiagramEdge X}
    (h : e ∈ D.lower.edges) : e ∈ D.edges :=
  D.forwardIncidence.mem_iff.mp (List.mem_append_right _ h)

def initialEdge (top : X) : DiagramEdge X := ⟨0, 0, 1, top⟩

def initial (top : X) : T.ShellingIncidence top [top] where
  vertexCount := 2
  edges := [initialEdge top]
  faces := []
  lower := DiagramPath.single (initialEdge top)
  topEdge := initialEdge top
  topEndpts := ⟨rfl, rfl, rfl⟩
  idsDistinct := by simp
  idBound := by simp [initialEdge]
  endpointsBound := by simp [initialEdge]
  verticesCovered := by
    intro n hn
    refine ⟨initialEdge top, by simp, ?_⟩
    dsimp [initialEdge]
    omega
  lowerSimple := by simp [DiagramPath.single, DiagramPath.edges, initialEdge]
  forwardIncidence := .refl _
  backwardIncidence := .refl _
  edgeBirthOrder := by simp
  faceEdges_injective := by simp

private theorem perm_move_block {α : Type*} (left block right : List α) :
    (left ++ block ++ right).Perm (block ++ (left ++ right)) :=
  (List.perm_append_comm (l₁ := left) (l₂ := block)).append_right right |>.trans
    (by rw [List.append_assoc])

open scoped List in
private theorem perm_splice {α : Type*} {faces left right cut paste edges : List α}
    (h : (faces ++ (left ++ cut ++ right)).Perm edges) :
    (cut ++ faces ++ (left ++ paste ++ right)) ~ (paste ++ edges) := by
  calc
    (cut ++ faces ++ (left ++ paste ++ right)) ~
        (cut ++ faces ++ (paste ++ (left ++ right))) :=
      (perm_move_block left paste right).append_left (cut ++ faces)
    _ ~ (paste ++ (cut ++ faces) ++ (left ++ right)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := cut ++ faces) (l₂ := paste)).append_right (left ++ right)
    _ ~ (paste ++ (faces ++ (cut ++ (left ++ right)))) := by
      simpa only [List.append_assoc] using
        ((List.perm_append_comm (l₁ := cut) (l₂ := faces)).append_right
          (left ++ right)).append_left paste
    _ ~ (paste ++ (faces ++ (left ++ cut ++ right))) :=
      ((perm_move_block left cut right).symm.append_left faces).append_left paste
    _ ~ (paste ++ edges) := h.append_left paste

private theorem nodup_insert_boundary {α : Type*} {l r : List α} {x : α}
    (h : (l ++ r).Nodup) (fresh : x ∉ l ++ r) :
    (l ++ x :: r).Nodup := by
  have p := perm_move_block l [x] r
  simpa only [List.append_assoc, List.singleton_append] using
    p.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, h⟩)

private theorem lower_split_single_bound (D : T.ShellingIncidence top path)
    {e : DiagramEdge X} {l r : List (DiagramEdge X)}
    (h : D.lower.edges = l ++ [e] ++ r) :
    e.source < D.vertexCount ∧ e.target < D.vertexCount :=
  D.endpointsBound _ (D.lower_mem (h ▸ by simp))

private theorem lower_split_pair_bound (D : T.ShellingIncidence top path)
    {e f : DiagramEdge X} {l r : List (DiagramEdge X)}
    (h : D.lower.edges = l ++ [e, f] ++ r) :
    (e.source < D.vertexCount ∧ e.target < D.vertexCount) ∧
    (f.source < D.vertexCount ∧ f.target < D.vertexCount) :=
  ⟨D.endpointsBound _ (D.lower_mem (h ▸ by simp)),
    D.endpointsBound _ (D.lower_mem (h ▸ by simp))⟩

theorem top_mem (D : T.ShellingIncidence top path) : D.topEdge ∈ D.edges :=
  D.backwardIncidence.mem_iff.mp (List.mem_append_right _ (by simp))

theorem boundary_vertices_bound (D : T.ShellingIncidence top path)
    {x : Nat} (h : x ∈ D.lower.edges.map DiagramEdge.source ++ [1]) :
    x < D.vertexCount := by
  rcases List.mem_append.mp h with hl | hr
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact (D.endpointsBound _ (D.lower_mem he)).1
  · have hx : x = 1 := List.mem_singleton.mp hr
    rw [hx, ← D.topEndpts.2.1]
    exact (D.endpointsBound _ D.top_mem).2

private theorem names_fresh (D : T.ShellingIncidence top path)
    {n : Nat} (hn : D.edges.length ≤ n) : n ∉ D.edges.map DiagramEdge.id := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact (Nat.not_lt_of_ge hn) (D.idBound _ he)

theorem face_edge_mem (D : T.ShellingIncidence top path)
    {f : T.DiagramTriangle} (hf : f ∈ D.faces) {e : DiagramEdge X} (he : e ∈ f.edges) :
    e ∈ D.edges := by
  rcases List.mem_append.mp (f.edges_perm_orientations.mem_iff.mp he) with h | h
  · exact D.forwardIncidence.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, h⟩))
  · exact D.backwardIncidence.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, h⟩))

private theorem faceEdges_injective_cons (D : T.ShellingIncidence top path)
    {f : T.DiagramTriangle} {e : DiagramEdge X} (he : e ∈ f.edges) (hfresh : e ∉ D.edges) :
    ∀ ⦃g h : T.DiagramTriangle⦄, g ∈ f :: D.faces → h ∈ f :: D.faces →
      (∀ a, a ∈ g.edges ↔ a ∈ h.edges) → g = h := by
  intro g h hg hh hedges
  rcases List.mem_cons.mp hg with hgf | hg
  · subst g
    rcases List.mem_cons.mp hh with hhf | hh
    · subst h
      rfl
    · exact (hfresh (D.face_edge_mem hh ((hedges e).mp he))).elim
  · rcases List.mem_cons.mp hh with hhf | hh
    · subst h
      exact (hfresh (D.face_edge_mem hg ((hedges e).mpr he))).elim
    · exact D.faceEdges_injective hg hh hedges

/-- Attach a face along one lower edge, replacing it by two new lower edges. -/
theorem exists_expand {before after : List X} (i : ι) (a b : G i)
    (D : T.ShellingIncidence top (before ++ [T.entry i (a * b)] ++ after)) :
    ∃ D' : T.ShellingIncidence top (before ++ [T.entry i a, T.entry i b] ++ after),
      D'.vertexCount = D.vertexCount + 1 ∧ D'.edges.length = D.edges.length + 2 ∧
        D'.faces.length = D.faces.length + 1 := by
  obtain ⟨e, left, right, he, hp⟩ := D.lower.exists_split_single
  let e₁ : DiagramEdge X := ⟨D.edges.length, e.source, D.vertexCount, T.entry i a⟩
  let e₂ : DiagramEdge X := ⟨D.edges.length + 1, D.vertexCount, e.target, T.entry i b⟩
  let p' : DiagramPath X 0 1 (before ++ [T.entry i a, T.entry i b] ++ after) :=
    left.append ((DiagramPath.single e₁).append (DiagramPath.single e₂)) |>.append right
  have hp' : p'.edges = left.edges ++ [e₁, e₂] ++ right.edges := by
    simp [p', DiagramPath.edges_append, DiagramPath.single, DiagramPath.edges]
  have hb := D.lower_split_single_bound hp
  have hsimple : (left.edges.map DiagramEdge.source ++ e.source ::
      (right.edges.map DiagramEdge.source ++ [1])).Nodup := by
    simpa [hp, List.append_assoc] using D.lowerSimple
  have hends : e.source ≠ e.target := by
    intro eq
    exact (List.nodup_cons.mp hsimple.of_append_right).1 (by rw [eq]; exact right.source_mem)
  let f : T.DiagramTriangle :=
    { left := e₁
      right := e₂
      diagonal := e
      joins := rfl
      sameSource := rfl
      sameTarget := rfl
      distinct := by
        have h₁ : e.source ≠ D.vertexCount := by omega
        have h₂ : D.vertexCount ≠ e.target := by omega
        simp [e₁, e₂, h₁, h₂, hends]
      valid := ⟨i, a, b, rfl, rfl, he.symm⟩
      expansion := true }
  refine ⟨
    { vertexCount := D.vertexCount + 1
      edges := e₁ :: e₂ :: D.edges
      faces := f :: D.faces
      lower := p'
      topEdge := D.topEdge
      topEndpts := D.topEndpts
      idsDistinct := ?_
      idBound := ?_
      endpointsBound := ?_
      verticesCovered := ?_
      lowerSimple := ?_
      forwardIncidence := ?_
      backwardIncidence := ?_
      edgeBirthOrder := ?_
      faceEdges_injective := ?_ }, rfl, by simp, rfl⟩
  · exact List.nodup_cons.mpr ⟨by simpa [e₁, e₂] using D.names_fresh (Nat.le_refl _),
      List.nodup_cons.mpr ⟨D.names_fresh (Nat.le_succ _), D.idsDistinct⟩⟩
  · intro j hj
    simp only [List.mem_cons, List.length_cons] at hj ⊢
    rcases hj with rfl | rfl | hj
    · dsimp [e₁]; omega
    · simp [e₂]
    · have hbound := D.idBound _ hj
      omega
  · intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · exact ⟨by dsimp [e₁]; omega, Nat.lt_succ_self _⟩
    · exact ⟨Nat.lt_succ_self _, by dsimp [e₂]; omega⟩
    · obtain ⟨h₁, h₂⟩ := D.endpointsBound _ hj
      exact ⟨Nat.lt_succ_of_lt h₁, Nat.lt_succ_of_lt h₂⟩
  · intro j hj
    by_cases hold : j < D.vertexCount
    · obtain ⟨e, he, hj'⟩ := D.verticesCovered j hold
      exact ⟨e, by simp [he], hj'⟩
    · exact ⟨e₁, by simp, Or.inr (by dsimp [e₁]; omega)⟩
  · have original : ((left.edges.map DiagramEdge.source ++ [e.source]) ++
        (right.edges.map DiagramEdge.source ++ [1])).Nodup := by
      simpa [List.append_assoc] using hsimple
    have hfresh : D.vertexCount ∉ (left.edges.map DiagramEdge.source ++ [e.source]) ++
        (right.edges.map DiagramEdge.source ++ [1]) := by
      intro hm
      apply Nat.lt_irrefl D.vertexCount
      apply D.boundary_vertices_bound
      simpa [hp, List.append_assoc] using hm
    simpa [hp', e₁, e₂, List.append_assoc] using nodup_insert_boundary original hfresh
  · simpa [hp', f, DiagramTriangle.forward] using
      perm_splice (cut := [e]) (paste := [e₁, e₂]) (by simpa [hp] using D.forwardIncidence)
  · simpa [f, DiagramTriangle.backward] using D.backwardIncidence.cons e₂ |>.cons e₁
  · intro j hj g hg g' hg'
    rcases List.mem_cons.mp hj with rfl | hj
    · have hge : g = e := by simpa [f, DiagramTriangle.forward] using hg
      have hnew : g' = e₁ ∨ g' = e₂ := by simpa [f, DiagramTriangle.backward] using hg'
      have hold := D.idBound e (D.lower_mem (hp ▸ by simp))
      subst g
      rcases hnew with rfl | rfl
      · exact hold
      · exact Nat.lt_succ_of_lt hold
    · exact D.edgeBirthOrder j hj g hg g' hg'
  · apply D.faceEdges_injective_cons (e := e₁)
    · simp [f, DiagramTriangle.edges]
    · intro he₁
      have h := D.idBound _ he₁
      exact (Nat.lt_irrefl _) h

/-- Attach a face along two lower edges, replacing them by one new lower edge. -/
theorem exists_contract {before after : List X} (i : ι) (a b : G i)
    (D : T.ShellingIncidence top (before ++ [T.entry i a, T.entry i b] ++ after)) :
    ∃ D' : T.ShellingIncidence top (before ++ [T.entry i (a * b)] ++ after),
      D'.vertexCount = D.vertexCount ∧ D'.edges.length = D.edges.length + 1 ∧
        D'.faces.length = D.faces.length + 1 := by
  obtain ⟨e, f, left, right, he, hf, hj, hp⟩ := D.lower.exists_split_pair
  let d : DiagramEdge X := ⟨D.edges.length, e.source, f.target, T.entry i (a * b)⟩
  let p' : DiagramPath X 0 1 (before ++ [T.entry i (a * b)] ++ after) :=
    (left.append (DiagramPath.single d)).append right
  have hp' : p'.edges = left.edges ++ [d] ++ right.edges := by
    simp [p', DiagramPath.edges_append, DiagramPath.single, DiagramPath.edges]
  have hb := D.lower_split_pair_bound hp
  let tail := right.edges.map DiagramEdge.source ++ [1]
  have hsimple : (left.edges.map DiagramEdge.source ++ e.source :: f.source :: tail).Nodup := by
    simpa [hp, List.append_assoc, tail] using D.lowerSimple
  have htail : f.target ∈ tail := right.source_mem
  have hthree : [e.source, e.target, f.target].Nodup := by
    obtain ⟨he', hf'⟩ := List.nodup_cons.mp hsimple.of_append_right
    have hes : e.source ≠ f.source := fun eq => he' (by simp [eq])
    have het : e.source ≠ f.target := fun eq => he' (by simp [eq, htail])
    have hft : f.source ≠ f.target := fun eq => (List.nodup_cons.mp hf').1 (eq ▸ htail)
    simp [hj, hes, het, hft]
  let face : T.DiagramTriangle :=
    { left := e
      right := f
      diagonal := d
      joins := hj
      sameSource := rfl
      sameTarget := rfl
      distinct := hthree
      valid := ⟨i, a, b, he.symm, hf.symm, rfl⟩
      expansion := false }
  refine ⟨
    { vertexCount := D.vertexCount
      edges := d :: D.edges
      faces := face :: D.faces
      lower := p'
      topEdge := D.topEdge
      topEndpts := D.topEndpts
      idsDistinct := ?_
      idBound := ?_
      endpointsBound := ?_
      verticesCovered := ?_
      lowerSimple := ?_
      forwardIncidence := ?_
      backwardIncidence := ?_
      edgeBirthOrder := ?_
      faceEdges_injective := ?_ }, rfl, rfl, rfl⟩
  · exact List.nodup_cons.mpr ⟨D.names_fresh (Nat.le_refl _), D.idsDistinct⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (D.idBound _ hj)
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨hb.1.1, hb.2.2⟩
    · exact D.endpointsBound _ hj
  · intro j hj
    obtain ⟨e, he, hj'⟩ := D.verticesCovered j hj
    exact ⟨e, by simp [he], hj'⟩
  · have hs : (e.source :: tail).Sublist (e.source :: f.source :: tail) :=
      (List.Sublist.refl tail).cons f.source |>.cons_cons e.source
    simpa [hp', d, List.append_assoc, tail] using
      hsimple.sublist (hs.append_left (left.edges.map DiagramEdge.source))
  · simpa [hp', face, DiagramTriangle.forward] using
      perm_splice (cut := [e, f]) (paste := [d]) (by simpa [hp] using D.forwardIncidence)
  · simpa [face, DiagramTriangle.backward] using D.backwardIncidence.cons d
  · intro j hj g hg g' hg'
    rcases List.mem_cons.mp hj with rfl | hj
    · have hge : g = e ∨ g = f := by simpa [face, DiagramTriangle.forward] using hg
      have hnew : g' = d := by simpa [face, DiagramTriangle.backward] using hg'
      subst g'
      rcases hge with rfl | rfl <;> exact D.idBound _ (D.lower_mem (hp ▸ by simp))
    · exact D.edgeBirthOrder j hj g hg g' hg'
  · apply D.faceEdges_injective_cons (e := d)
    · simp [face, DiagramTriangle.edges]
    · intro hd
      have h := D.idBound _ hd
      exact (Nat.lt_irrefl _) h

/-- Realize a sequence of attachments with explicit, consistently numbered
vertices, edges, faces and both incidences at every edge. -/
theorem realize {top path} (s : T.TriangleShelling top path) :
    ∃ D : T.ShellingIncidence top path, D.vertexCount = s.vertexCount ∧
      D.edges.length = s.edgeCount ∧ D.faces.length = s.faceCount := by
  induction s with
  | initial => exact ⟨initial top, rfl, rfl, rfl⟩
  | expand before after i a b s ih =>
    obtain ⟨D, hv, he, hf⟩ := ih
    obtain ⟨D', hv', he', hf'⟩ := D.exists_expand i a b
    exact ⟨D', hv'.trans (congrArg (· + 1) hv),
      he'.trans (congrArg (· + 2) he), hf'.trans (congrArg (· + 1) hf)⟩
  | contract before after i a b s ih =>
    obtain ⟨D, hv, he, hf⟩ := ih
    obtain ⟨D', hv', he', hf'⟩ := D.exists_contract i a b
    exact ⟨D', hv'.trans hv, he'.trans (congrArg (· + 1) he), hf'.trans (congrArg (· + 1) hf)⟩

/-- Positive and negative incidences separately enumerate every edge exactly
once, even when parallel edges have equal labels. -/
theorem incidence_ids_nodup (D : T.ShellingIncidence top path) :
    ((D.faces.flatMap DiagramTriangle.forward ++ D.lower.edges).map DiagramEdge.id).Nodup ∧
      ((D.faces.flatMap DiagramTriangle.backward ++ [D.topEdge]).map DiagramEdge.id).Nodup :=
  ⟨(D.forwardIncidence.map _).nodup_iff.mpr D.idsDistinct,
    (D.backwardIncidence.map _).nodup_iff.mpr D.idsDistinct⟩

/-- A nontrivial equality of generators yields a labelled bigon whose two
boundary edges are distinct, with its Euler and triangle-side counts. -/
theorem bigon_of_generator_eq {top bottom : X} (hne : top ≠ bottom)
    (h : T.generator top = T.generator bottom) :
    ∃ (D : T.ShellingIncidence top [bottom]) (e : DiagramEdge X),
      D.lower.edges = [e] ∧ D.topEdge.id ≠ e.id ∧
        D.vertexCount + D.faces.length = D.edges.length + 1 ∧
        3 * D.faces.length + 2 = 2 * D.edges.length := by
  obtain ⟨s⟩ := T.triangleShelling_of_generator_eq h
  obtain ⟨D, hv, he, hf⟩ := realize s
  obtain ⟨e, _, _, hlabel, hlower⟩ := D.lower.exists_singleton
  have htop : D.topEdge ∈ D.edges := D.top_mem
  have hbottom : e ∈ D.edges := D.lower_mem (hlower ▸ by simp)
  have different : D.topEdge.id ≠ e.id := by
    intro heq
    have edgesInj : ∀ a ∈ D.edges, ∀ b ∈ D.edges, DiagramEdge.id a = DiagramEdge.id b → a = b := by
      exact List.inj_on_of_nodup_map D.idsDistinct
    have same := edgesInj D.topEdge htop e hbottom heq
    exact hne (D.topEndpts.2.2.symm.trans ((congrArg DiagramEdge.label same).trans hlabel))
  exact ⟨D, e, hlower, different, by simpa [hv, hf, he] using s.bigon_counts⟩

def endpointOccurrences (D : T.ShellingIncidence top path) : List Nat :=
  D.edges.flatMap (fun e => [e.source, e.target])

/-- The vertex degree, counted with edge multiplicities. -/
def degree (D : T.ShellingIncidence top path) (n : Nat) : Nat :=
  D.endpointOccurrences.count n

theorem handshake (D : T.ShellingIncidence top path) :
    ∑ n ∈ Finset.range D.vertexCount, D.degree n = 2 * D.edges.length := by
  have hsub : D.endpointOccurrences.toFinset ⊆ Finset.range D.vertexCount := by
    intro n hn
    obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hn)
    obtain ⟨hb₁, hb₂⟩ := D.endpointsBound _ he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    exact Finset.mem_range.mpr (hs.elim (· ▸ hb₁) (· ▸ hb₂))
  change (∑ n ∈ Finset.range D.vertexCount, D.endpointOccurrences.count n) = _
  rw [← Finset.sum_subset hsub, List.sum_toFinset_count_eq_length]
  · have hlen (l : List (DiagramEdge X)) :
        (l.flatMap (fun e => [e.source, e.target])).length = 2 * l.length := by
      induction l with
      | nil => rfl
      | cons e l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil, ih]; omega
    exact hlen D.edges
  · intro n _ hn
    exact List.count_eq_zero_of_not_mem (fun hn' => hn (List.mem_toFinset.mpr hn'))

private theorem degree_ge_two (D : T.ShellingIncidence top path) {a b : DiagramEdge X}
    (ha : a ∈ D.edges) (hb : b ∈ D.edges) (hdiff : a ≠ b) {n : Nat}
    (hna : n ∈ [a.source, a.target]) (hnb : n ∈ [b.source, b.target]) :
    2 ≤ D.degree n := by
  classical
  have hba : b ∈ D.edges.erase a := (List.mem_erase_of_ne hdiff.symm).mpr hb
  have perm := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hba).cons a)
  have heq := (perm.flatMap_right (fun e => [e.source, e.target])).count_eq n
  have haCount : 0 < List.count n [a.source, a.target] := List.count_pos_iff.mpr hna
  have hbCount : 0 < List.count n [b.source, b.target] := List.count_pos_iff.mpr hnb
  change 2 ≤ D.endpointOccurrences.count n
  rw [endpointOccurrences, heq]
  simp only [List.flatMap_cons, List.count_append]
  omega


theorem face_of_interior_edge {bottom : X} (D : T.ShellingIncidence top [bottom])
    {e : DiagramEdge X} (he : e ∈ D.edges) {v : Nat} (hv : v ∈ [e.source, e.target])
    (hi : 2 ≤ v) : ∃ f ∈ D.faces, e ∈ f.edges := by
  have hnot : e ∉ D.lower.edges := by
    obtain ⟨bot, hs, ht, _, hbot⟩ := D.lower.exists_singleton
    rw [hbot]
    intro heq
    have same := List.mem_singleton.mp heq
    subst e
    simp [hs, ht] at hv
    omega
  have hfwd := D.forwardIncidence.mem_iff.mpr he
  rcases List.mem_append.mp hfwd with hh | hh
  · obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp hh
    exact ⟨f, hf, f.edges_perm_orientations.mem_iff.mpr (List.mem_append_left _ hfe)⟩
  · exact (hnot hh).elim

theorem interior_degree_ge_two {bottom : X} (D : T.ShellingIncidence top [bottom])
    {v : Nat} (hi : 2 ≤ v) (hv : v < D.vertexCount) : 2 ≤ D.degree v := by
  obtain ⟨e, he, hj⟩ := D.verticesCovered v hv
  have hj' : v ∈ [e.source, e.target] := by simpa using hj
  obtain ⟨f, hf, hfe⟩ := D.face_of_interior_edge he hj' hi
  obtain ⟨e', he', different, hj''⟩ := f.other_incident_edge hfe hj'
  exact D.degree_ge_two he (D.face_edge_mem hf he') different hj' hj''

/-- The Euler and side counts of a bigon give an interior vertex of
degree at most five. -/
theorem low_degree_of_bigon_counts {bottom : X} (D : T.ShellingIncidence top [bottom])
    (e : DiagramEdge X) (hlower : D.lower.edges = [e]) (hids : D.topEdge.id ≠ e.id)
    (heuler : D.vertexCount + D.faces.length = D.edges.length + 1)
    (hfaces : 3 * D.faces.length + 2 = 2 * D.edges.length) :
    ∃ v : Nat, 2 ≤ v ∧ v < D.vertexCount ∧ 2 ≤ D.degree v ∧ D.degree v ≤ 5 := by
  obtain ⟨e', hs, ht, _, he'⟩ := D.lower.exists_singleton
  have hab : e = e' := by simpa only [hlower, List.cons.injEq, and_true] using he'
  subst e'
  have hv : 2 ≤ D.vertexCount := by
    have := (D.endpointsBound _ D.top_mem).2
    rw [D.topEndpts.2.1] at this
    omega
  have hcut : D.vertexCount - 2 + 2 = D.vertexCount := by omega
  let degrees := (List.range (D.vertexCount - 2)).map (fun i => D.degree (i + 2))
  have hdLength : degrees.length + 2 = D.vertexCount := by simpa [degrees] using hcut
  have hsum : degrees.sum + D.degree 0 + D.degree 1 = 2 * D.edges.length := by
    have conv : degrees.sum = ∑ n ∈ Finset.range (D.vertexCount - 2), D.degree (n + 2) := by
      dsimp only [degrees]
      rw [← List.sum_toFinset _ (List.nodup_range)]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_range, Finset.mem_range]
    have htotal := D.handshake
    rw [← hcut, Finset.sum_range_succ', Finset.sum_range_succ'] at htotal
    rw [conv]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htotal
  have heMem : e ∈ D.edges := D.lower_mem (hlower ▸ by simp)
  have distinct : D.topEdge ≠ e := fun eq => hids (congrArg DiagramEdge.id eq)
  have degree₀ : 2 ≤ D.degree 0 := D.degree_ge_two D.top_mem heMem distinct
    (by simp [D.topEndpts.1]) (by simp [hs])
  have degree₁ : 2 ≤ D.degree 1 := D.degree_ge_two D.top_mem heMem distinct
    (by simp [D.topEndpts.2.1]) (by simp [ht])
  obtain ⟨d, hd, hsmall⟩ := bigon_has_low_interior_degree degrees D.edges.length D.faces.length
    (D.degree 0) (D.degree 1) (by rw [hdLength]; exact heuler) hfaces hsum degree₀ degree₁
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hd
  have hn' := List.mem_range.mp hn
  exact ⟨n + 2, by omega, by omega,
    D.interior_degree_ge_two (by omega) (by omega), hsmall⟩

/-- An equality of distinct generators gives an actual bigon with a vertex
strictly inside its boundary and of edge degree at most five. -/
theorem low_degree_bigon_of_generator_eq {top bottom : X} (hne : top ≠ bottom)
    (h : T.generator top = T.generator bottom) :
    ∃ (D : T.ShellingIncidence top [bottom]) (e : DiagramEdge X) (v : Nat),
      D.lower.edges = [e] ∧ D.topEdge.id ≠ e.id ∧ 2 ≤ v ∧ v < D.vertexCount ∧
        2 ≤ D.degree v ∧ D.degree v ≤ 5 := by
  obtain ⟨D, e, hlower, hids, heuler, hfaces⟩ := bigon_of_generator_eq hne h
  obtain ⟨v, hvi, hvb, hd₂, hd₅⟩ := D.low_degree_of_bigon_counts e hlower hids heuler hfaces
  exact ⟨D, e, v, hlower, hids, hvi, hvb, hd₂, hd₅⟩

end ShellingIncidence
end MultiplicationTables

end RamseyGroups
