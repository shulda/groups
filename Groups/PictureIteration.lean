module

public import Groups.FreeExtension
public import Groups.PictureRamsey
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace RamseyGroups

/-- A set picture over a fixed base, with a distinguished family of charts
used for the Ramsey arrow. Additional charts can be used to cover cliques. -/
structure ProjectedPicture (B C : Type) where
  Points : Type
  Index : Type
  [finitePoints : Finite Points]
  [finiteIndex : Finite Index]
  chart : Index → B ↪ Points
  active : Set Index
  project : Points → C
  project_injective : ∀ i, Function.Injective (project ∘ chart i)

attribute [instance] ProjectedPicture.finitePoints ProjectedPicture.finiteIndex

namespace ProjectedPicture

variable {A B C K : Type}

def projectedChart (P : ProjectedPicture B C) (i : P.Index) : B ↪ C :=
  ⟨P.project ∘ P.chart i, P.project_injective i⟩

def marks (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) (i : P.Index) :
    Set (Set P.Points) :=
  {s | ∃ p ∈ patterns, Set.range (P.chart i ∘ p) = s}

def HasRamseyActiveCharts (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) (K : Type) :
    Prop :=
  ∀ colour : Set P.Points → K, ∃ i ∈ P.active, MarksMonochromatic (P.marks patterns) colour i

def OverBase (P : ProjectedPicture B C) (base : Set (B ↪ C)) : Prop :=
  ∀ i, P.projectedChart i ∈ base

/-- A part-preserving map of whole pictures carries active charts to active charts. -/
structure Embedding (P Q : ProjectedPicture B C) where
  point : P.Points ↪ Q.Points
  index : P.Index → Q.Index
  map_chart : ∀ i b, point (P.chart i b) = Q.chart (index i) b
  map_active : ∀ ⦃i⦄, i ∈ P.active → index i ∈ Q.active
  map_project : ∀ x, Q.project (point x) = P.project x

def Embedding.refl (P : ProjectedPicture B C) : Embedding P P where
  point := Function.Embedding.refl _
  index := id
  map_chart _ _ := rfl
  map_active := by
    intro i h
    exact h
  map_project _ := rfl

def Embedding.trans {P Q R : ProjectedPicture B C}
    (f : Embedding P Q) (g : Embedding Q R) : Embedding P R where
  point := f.point.trans g.point
  index := g.index ∘ f.index
  map_chart i b := by
    change g.point (f.point (P.chart i b)) = R.chart (g.index (f.index i)) b
    rw [f.map_chart, g.map_chart]
  map_active := by
    intro i h
    exact g.map_active (f.map_active h)
  map_project x := by
    change R.project (g.point (f.point x)) = P.project x
    rw [g.map_project, f.map_project]

theorem Embedding.image_mark {P Q : ProjectedPicture B C} (e : Embedding P Q)
    {i : P.Index} {patterns : Set (A ↪ B)} {s : Set P.Points}
    (hs : s ∈ P.marks patterns i) : e.point '' s ∈ Q.marks patterns (e.index i) := by
  obtain ⟨p, hp, rfl⟩ := hs
  refine ⟨p, hp, ?_⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun a => (e.map_chart i (p a)).symm)

theorem Embedding.project_image {P Q : ProjectedPicture B C} (e : Embedding P Q)
    (s : Set P.Points) : Q.project '' (e.point '' s) = P.project '' s := by
  rw [Set.image_image]
  exact congrArg (fun f : P.Points → C => f '' s) (funext e.map_project)

/-- All active marks lying over a single base footprint get the same colour. -/
def MonochromaticOver (P : ProjectedPicture B C) (patterns : Set (A ↪ B))
    (colour : Set P.Points → K) (footprint : Set C) : Prop :=
  ∀ ⦃i j s t⦄, i ∈ P.active → j ∈ P.active →
    s ∈ P.marks patterns i → t ∈ P.marks patterns j →
    P.project '' s = footprint → P.project '' t = footprint → colour s = colour t

theorem Embedding.pull_mono {P Q : ProjectedPicture B C} (e : Embedding P Q)
    {patterns : Set (A ↪ B)} {colour : Set Q.Points → K} {footprint : Set C}
    (h : Q.MonochromaticOver patterns colour footprint) :
    P.MonochromaticOver patterns (fun s => colour (e.point '' s)) footprint := by
  intro i j s t hi hj hs ht hsp htp
  exact h (e.map_active hi) (e.map_active hj) (e.image_mark hs) (e.image_mark ht)
    ((e.project_image s).trans hsp) ((e.project_image t).trans htp)

/-- A single partite step provides an embedded source on which the colours
over the prescribed footprint are constant. -/
def Resolves (P Q : ProjectedPicture B C) (patterns : Set (A ↪ B))
    (K : Type) (footprint : Set C) : Prop :=
  ∀ colour : Set Q.Points → K, ∃ e : Embedding P Q,
    P.MonochromaticOver patterns (fun s => colour (e.point '' s)) footprint

/-- Run the partite steps forward and read any final colouring backwards.
Previously homogenized footprints remain homogeneous under the embeddings. -/
theorem exists_resolve_footprints (patterns : Set (A ↪ B))
    (invariant : ProjectedPicture B C → Prop) (permitted : Set (Set C))
    (step : ∀ P, invariant P → ∀ s ∈ permitted, ∃ Q, invariant Q ∧ P.Resolves Q patterns K s)
    (P : ProjectedPicture B C) (hP : invariant P) (footprints : Finset (Set C))
    (hfoot : ∀ s ∈ footprints, s ∈ permitted) :
    ∃ Q, invariant Q ∧ ∀ colour : Set Q.Points → K, ∃ e : Embedding P Q,
      ∀ s ∈ footprints,
        P.MonochromaticOver patterns (fun t => colour (e.point '' t)) s := by
  classical
  induction footprints using Finset.induction_on with
  | empty => exact ⟨P, hP, fun _ => ⟨.refl P, by simp⟩⟩
  | @insert s footprints _ ih =>
      obtain ⟨Q, hQ, hres⟩ := ih (fun t ht => hfoot t (Finset.mem_insert_of_mem ht))
      obtain ⟨R, hR, hstep⟩ := step Q hQ s (hfoot s (Finset.mem_insert_self _ _))
      refine ⟨R, hR, fun colour => ?_⟩
      obtain ⟨g, hg⟩ := hstep colour
      obtain ⟨f, hf⟩ := hres (fun t => colour (g.point '' t))
      refine ⟨f.trans g, ?_⟩
      intro t ht
      have he (u : Set P.Points) : (f.trans g).point '' u = g.point '' (f.point '' u) := by
        exact (Set.image_image (f := f.point) (g := g.point) (s := u)).symm
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simpa only [he] using f.pull_mono hg
      · simpa only [he] using hf t ht

/-- A base footprint is an actual marked image in one of the base charts. -/
def baseFootprints (base : Set (B ↪ C)) (patterns : Set (A ↪ B)) : Set (Set C) :=
  {s | ∃ j ∈ base, ∃ p ∈ patterns, Set.range (j ∘ p) = s}

theorem image_mark_mem_baseFootprints {P : ProjectedPicture B C} {base : Set (B ↪ C)}
    (hP : P.OverBase base) {patterns : Set (A ↪ B)} {i : P.Index} {s : Set P.Points}
    (hs : s ∈ P.marks patterns i) : P.project '' s ∈ baseFootprints base patterns := by
  obtain ⟨p, hp, rfl⟩ := hs
  exact ⟨P.projectedChart i, hP i, p, hp, Set.range_comp P.project (P.chart i ∘ p)⟩

/-- If the colours read back to the initial picture depend only on the base
footprint, a Ramsey choice in the base lifts to an active chart. -/
theorem exists_mono_chart_of_base {P : ProjectedPicture B C} [Nonempty K]
    {base : Set (B ↪ C)} {patterns : Set (A ↪ B)} (hP : P.OverBase base)
    (lifts : ∀ j ∈ base, ∃ i ∈ P.active, P.projectedChart i = j)
    (baseRamsey : ∀ colour : Set C → K, ∃ j ∈ base,
      ∀ p ∈ patterns, ∀ q ∈ patterns, colour (Set.range (j ∘ p)) = colour (Set.range (j ∘ q)))
    (colour : Set P.Points → K)
    (hmono : ∀ s ∈ baseFootprints base patterns, P.MonochromaticOver patterns colour s) :
    ∃ i ∈ P.active, MarksMonochromatic (P.marks patterns) colour i := by
  classical
  let witness (footprint : Set C) :=
    ∃ i ∈ P.active, ∃ s ∈ P.marks patterns i, P.project '' s = footprint
  let baseColour (footprint : Set C) : K :=
    if h : witness footprint then colour (Classical.choose (Classical.choose_spec h).2)
    else Classical.choice inferInstance
  have compare {i : P.Index} {s : Set P.Points} (hi : i ∈ P.active)
      (hs : s ∈ P.marks patterns i) : baseColour (P.project '' s) = colour s := by
    have h : witness (P.project '' s) := ⟨i, hi, s, hs, rfl⟩
    have hi' := (Classical.choose_spec h).1
    have hs' := Classical.choose_spec (Classical.choose_spec h).2
    dsimp only [baseColour]
    rw [dite_eq_left h]
    exact hmono _ (image_mark_mem_baseFootprints hP hs) hi' hi hs'.1 hs hs'.2 rfl
  obtain ⟨j, hj, hjmono⟩ := baseRamsey baseColour
  obtain ⟨i, hi, hij⟩ := lifts j hj
  refine ⟨i, hi, ?_⟩
  rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  rw [← compare hi ⟨p, hp, rfl⟩, ← compare hi ⟨q, hq, rfl⟩]
  have hproj (a : A ↪ B) : P.project '' Set.range (P.chart i ∘ a) = Set.range (j ∘ a) := by
    rw [← hij, ← Set.range_comp]
    rfl
  rw [hproj p, hproj q]
  exact hjmono p hp q hq

/-- The outer partite iteration over all footprints of a finite base. Geometry
is preserved through the supplied local partite step. -/
theorem exists_ramsey_picture_of_partite_step [Finite C] [Nonempty K]
    (base : Set (B ↪ C)) (patterns : Set (A ↪ B)) (invariant : ProjectedPicture B C → Prop)
    (baseRamsey : ∀ colour : Set C → K, ∃ j ∈ base,
      ∀ p ∈ patterns, ∀ q ∈ patterns, colour (Set.range (j ∘ p)) = colour (Set.range (j ∘ q)))
    (step : ∀ P, invariant P → ∀ s ∈ baseFootprints base patterns,
      ∃ Q, invariant Q ∧ P.Resolves Q patterns K s)
    (P : ProjectedPicture B C) (hP : invariant P) (hbase : P.OverBase base)
    (lifts : ∀ j ∈ base, ∃ i ∈ P.active, P.projectedChart i = j) :
    ∃ Q, invariant Q ∧ Q.HasRamseyActiveCharts patterns K := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let footprints : Finset (Set C) :=
    Finset.univ.filter (fun s => s ∈ baseFootprints base patterns)
  have hfoot (s : Set C) : s ∈ footprints ↔ s ∈ baseFootprints base patterns := by
    simp [footprints]
  obtain ⟨Q, hQ, hresolve⟩ := exists_resolve_footprints patterns invariant _ step P hP
    footprints (fun s hs => (hfoot s).mp hs)
  refine ⟨Q, hQ, fun colour => ?_⟩
  obtain ⟨e, he⟩ := hresolve colour
  obtain ⟨i, hi, hmono⟩ := exists_mono_chart_of_base hbase lifts baseRamsey
    (fun s => colour (e.point '' s)) (fun s hs => he s ((hfoot s).mpr hs))
  refine ⟨e.index i, e.map_active hi, ?_⟩
  rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  have hmark (p : A ↪ B) :
      e.point '' Set.range (P.chart i ∘ p) = Set.range (Q.chart (e.index i) ∘ p) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun a => e.map_chart i (p a))
  rw [← hmark p, ← hmark q]
  exact hmono ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩

end ProjectedPicture

end RamseyGroups
