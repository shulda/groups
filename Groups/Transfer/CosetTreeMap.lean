module

public import Groups.Transfer.CosetTree

@[expose] public section

/-! Maps between the coset trees induced by embeddings of star diagrams. -/

namespace RamseyGroups.Transfer.StarAmalgam

open Monoid

universe u v

section RangeReflection

variable {ι : Type v} {C C' : Type u} {P E P' E' : ι → Type u}
  [Group C] [Group C'] [∀ i, Group (P i)] [∀ i, Group (E i)]
  [∀ i, Group (P' i)] [∀ i, Group (E' i)]
variable (c : ∀ i, E i →* C) (l : ∀ i, E i →* P i)
variable (c' : ∀ i, E' i →* C') (l' : ∀ i, E' i →* P' i)
variable (fC : C →* C') (fP : ∀ i, P i →* P' i) (fE : ∀ i, E i →* E' i)
variable (hC : ∀ i, fC.comp (c i) = (c' i).comp (fE i))
variable (hP : ∀ i, (fP i).comp (l i) = (l' i).comp (fE i))
variable (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i))
variable (hc' : ∀ i, Function.Injective (c' i)) (hl' : ∀ i, Function.Injective (l' i))
variable (hfC : Function.Injective fC) (hfP : ∀ i, Function.Injective (fP i))
variable (hfE : ∀ i, Function.Injective (fE i))
variable (hrC : ∀ i x, fC x ∈ (c' i).range → x ∈ (c i).range)
variable (hrP : ∀ i x, fP i x ∈ (l' i).range → x ∈ (l i).range)

private theorem pairEdge_injective
    {C : Type u} {P E : ι → Type u} [Group C] [∀ i, Group (P i)] [∀ i, Group (E i)]
    (c : ∀ i, E i →* C) (l : ∀ i, E i →* P i)
    (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i))
    (i : ι) : ∀ b, Function.Injective (pairEdge (c i) (l i) b)
  | false => hc i
  | true => hl i

include hfC hfP in
private theorem binaryVertexMap_injective (i : ι) :
    ∀ b, Function.Injective (binaryVertexMap fC fP i b)
  | false => hfC
  | true => hfP i

include hrC hrP in
private theorem binaryVertexMap_reflects (i : ι) :
    ∀ b x, binaryVertexMap fC fP i b x ∈ (pairEdge (c' i) (l' i) b).range →
      x ∈ (pairEdge (c i) (l i) b).range
  | false => hrC i
  | true => hrP i

include hc hl hc' hl' hfC hfP hrC hrP in
private theorem binaryAmalgamMap_mem_factor (i : ι) (b : Bool) (x : BinaryAmalgam c l i) :
    binaryAmalgamMap c l c' l' fC fP fE hC hP i x ∈
      (PushoutI.of (φ := pairEdge (c' i) (l' i)) b).range ↔
      x ∈ (PushoutI.of (φ := pairEdge (c i) (l i)) b).range :=
  amalgamMap_mem_factor_iff _ _ _ (pairEdge_injective c l hc hl i)
    (pairEdge_injective c' l' hc' hl' i) (binaryVertexMap_injective fC fP hfC hfP i)
    (binaryVertexMap_reflects c l c' l' fC fP hrC hrP i) b x

include hc hl hc' hl' hfC hfP hfE hrC hrP in
private theorem binaryAmalgamMap_injective (i : ι) :
    Function.Injective (binaryAmalgamMap c l c' l' fC fP fE hC hP i) :=
  amalgamMap_injective _ _ _ (pairEdge_injective c l hc hl i)
    (pairEdge_injective c' l' hc' hl' i) (binaryVertexMap_injective fC fP hfC hfP i)
    (binaryVertexMap_reflects c l c' l' fC fP hrC hrP i) (hfE i)

include hc hl hc' hl' hfC hfP hfE hrC hrP in
/-- The diagram injection reflects membership in the central group. -/
theorem map_mem_center_iff (g : StarAmalgam c l) :
    map c l c' l' fC fP fE hC hP g ∈ (center c' l').range ↔ g ∈ (center c l).range :=
  amalgamMap_mem_base_iff _ _ _
    (fun i => PushoutI.of_injective (pairEdge_injective c l hc hl i) false)
    (fun i => PushoutI.of_injective (pairEdge_injective c' l' hc' hl' i) false)
    (binaryAmalgamMap_injective c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP)
    (fun i g => (binaryAmalgamMap_mem_factor c l c' l' fC fP fE hC hP hc hl hc' hl'
      hfC hfP hrC hrP i false g).mp) g

include hc hl hc' hl' hfC hfP hfE hrC hrP in
/-- The diagram injection reflects membership in each leaf group. -/
theorem map_mem_leaf_iff (i : ι) (g : StarAmalgam c l) :
    map c l c' l' fC fP fE hC hP g ∈ (leaf c' l' i).range ↔ g ∈ (leaf c l i).range := by
  constructor
  · rintro ⟨x, hx⟩
    have hg : map c l c' l' fC fP fE hC hP g ∈
      (PushoutI.of (φ := centerInBinary c' l') i).range := ⟨leafInBinary c' l' i x, hx⟩
    have reflect := amalgamMap_mem_factor_iff
      (binaryAmalgamMap c l c' l' fC fP fE hC hP) fC
      (binaryAmalgamMap_center c l c' l' fC fP fE hC hP)
      (fun i => PushoutI.of_injective (pairEdge_injective c l hc hl i) false)
      (fun i => PushoutI.of_injective (pairEdge_injective c' l' hc' hl' i) false)
      (binaryAmalgamMap_injective c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP)
      (fun i g => (binaryAmalgamMap_mem_factor c l c' l' fC fP fE hC hP hc hl hc' hl'
        hfC hfP hrC hrP i false g).mp) i g
    obtain ⟨z, rfl⟩ := reflect.mp hg
    have outside :
        Function.Injective (PushoutI.of (φ := centerInBinary c' l') i) :=
      PushoutI.of_injective
        (fun j => PushoutI.of_injective (pairEdge_injective c' l' hc' hl' j) false) i
    have hx' : leafInBinary c' l' i x =
        binaryAmalgamMap c l c' l' fC fP fE hC hP i z := by
      apply outside
      change leaf c' l' i x = _
      simpa only [map, amalgamMap_of] using hx
    obtain ⟨y, rfl⟩ :=
      (binaryAmalgamMap_mem_factor c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hrC hrP i true z).mp
        ⟨x, hx'⟩
    exact ⟨y, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fP i x, (map_leaf c l c' l' fC fP fE hC hP i x).symm⟩

end RangeReflection

section CosetMap

variable {ι : Type v} {C C' : Type u} {P E P' E' : ι → Type u}
  [Group C] [Group C'] [∀ i, Group (P i)] [∀ i, Group (E i)]
  [∀ i, Group (P' i)] [∀ i, Group (E' i)]
variable {c : ∀ i, E i →* C} {l : ∀ i, E i →* P i}
variable {c' : ∀ i, E' i →* C'} {l' : ∀ i, E' i →* P' i}
variable (f : StarAmalgam c l →* StarAmalgam c' l')
variable (mapC : ∀ g, g ∈ (center c l).range → f g ∈ (center c' l').range)
variable (mapP : ∀ i g, g ∈ (leaf c l i).range → f g ∈ (leaf c' l' i).range)

def cosetMap {H K : Type*} [Group H] [Group K] (f : H →* K)
    {A : Subgroup H} {B : Subgroup K} (h : ∀ x, x ∈ A → f x ∈ B) :
    (H ⧸ A) → (K ⧸ B) :=
  Quotient.map' f (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    rw [← map_inv, ← map_mul]
    exact h _ (QuotientGroup.leftRel_apply.mp hab))

private theorem cosetMap_injective {H K : Type*} [Group H] [Group K] (f : H →* K)
    {A : Subgroup H} {B : Subgroup K} (h : ∀ x, x ∈ A → f x ∈ B)
    (h' : ∀ x, f x ∈ B → x ∈ A) : Function.Injective (cosetMap f h) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  apply QuotientGroup.eq.mpr
  apply h'
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.mp hab

/-- A homomorphism mapping central and leaf subgroups into their corresponding
subgroups induces a graph homomorphism of their coset graphs. -/
def cosetGraphHom : cosetGraph c l →g cosetGraph c' l' where
  toFun a := match a with
    | .inl q => .inl (cosetMap f mapC q)
    | .inr ⟨i, q⟩ => .inr ⟨i, cosetMap f (mapP i) q⟩
  map_rel' := by
    rintro a b ⟨i, g, h | h⟩
    · rcases h with ⟨rfl, rfl⟩
      exact cosetGraph_adj c' l' i (f g)
    · rcases h with ⟨rfl, rfl⟩
      exact (cosetGraph_adj c' l' i (f g)).symm

@[simp] theorem cosetGraphHom_central (x : StarAmalgam c l) :
    cosetGraphHom f mapC mapP (centralCoset c l x) = centralCoset c' l' (f x) := rfl

@[simp] theorem cosetGraphHom_leaf (i : ι) (x : StarAmalgam c l) :
    cosetGraphHom f mapC mapP (leafCoset c l i x) = leafCoset c' l' i (f x) := rfl

/-- Reflection of central and leaf subgroup membership makes the induced map
of coset graphs injective. -/
theorem cosetGraphHom_injective
    (reflectC : ∀ g, f g ∈ (center c' l').range → g ∈ (center c l).range)
    (reflectP : ∀ i g, f g ∈ (leaf c' l' i).range → g ∈ (leaf c l i).range) :
    Function.Injective (cosetGraphHom f mapC mapP) := by
  intro a b hab
  rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
  · have he : cosetMap f mapC a = cosetMap f mapC b := Sum.inl.inj hab
    exact congrArg Sum.inl (cosetMap_injective f mapC reflectC he)
  · change Sum.inl _ = Sum.inr _ at hab
    cases hab
  · change Sum.inr _ = Sum.inl _ at hab
    cases hab
  · have he := Sum.inr.inj hab
    have hij : i = j := congrArg Sigma.fst he
    subst j
    have hcoset := eq_of_heq (Sigma.mk.inj he).2
    exact congrArg (fun z => Sum.inr (⟨i, z⟩ : Σ j, StarAmalgam c l ⧸ (leaf c l j).range))
      (cosetMap_injective f (mapP i) (reflectP i) hcoset)

/-- An injective homomorphism between the coset trees maps their paths
to the unique paths between the images of their endpoints. -/
def cosetGraphEmbedding
    (reflectC : ∀ g, f g ∈ (center c' l').range → g ∈ (center c l).range)
    (reflectP : ∀ i g, f g ∈ (leaf c' l' i).range → g ∈ (leaf c l i).range) :
    cosetGraph c l ↪g cosetGraph c' l' where
  toFun := cosetGraphHom f mapC mapP
  inj' := cosetGraphHom_injective f mapC mapP reflectC reflectP
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab
      obtain ⟨p, hp⟩ := (cosetGraph_connected c l).exists_isPath a b
      let F := cosetGraphHom f mapC mapP
      have hF := cosetGraphHom_injective f mapC mapP reflectC reflectP
      have eqPaths : SimpleGraph.Path.map F hF (⟨p, hp⟩ : (cosetGraph c l).Path a b) =
          SimpleGraph.Path.singleton hab :=
        (cosetGraph_acyclic c' l').subsingleton_path _ _ |>.elim _ _
      apply SimpleGraph.Walk.adj_of_length_eq_one (p := p)
      simpa using congrArg (fun r : (cosetGraph c' l').Path (F a) (F b) => r.val.length) eqPaths
    · exact (cosetGraphHom f mapC mapP).map_adj

end CosetMap

section DiagramCosetMap

variable {ι : Type v} {C C' : Type u} {P E P' E' : ι → Type u}
  [Group C] [Group C'] [∀ i, Group (P i)] [∀ i, Group (E i)]
  [∀ i, Group (P' i)] [∀ i, Group (E' i)]
variable (c : ∀ i, E i →* C) (l : ∀ i, E i →* P i)
variable (c' : ∀ i, E' i →* C') (l' : ∀ i, E' i →* P' i)
variable (fC : C →* C') (fP : ∀ i, P i →* P' i) (fE : ∀ i, E i →* E' i)
variable (hC : ∀ i, fC.comp (c i) = (c' i).comp (fE i))
variable (hP : ∀ i, (fP i).comp (l i) = (l' i).comp (fE i))
variable (hc : ∀ i, Function.Injective (c i)) (hl : ∀ i, Function.Injective (l i))
variable (hc' : ∀ i, Function.Injective (c' i)) (hl' : ∀ i, Function.Injective (l' i))
variable (hfC : Function.Injective fC) (hfP : ∀ i, Function.Injective (fP i))
variable (hfE : ∀ i, Function.Injective (fE i))
variable (hrC : ∀ i x, fC x ∈ (c' i).range → x ∈ (c i).range)
variable (hrP : ∀ i x, fP i x ∈ (l' i).range → x ∈ (l i).range)

/-- An embedding of star diagrams which reflects membership in the edge
subgroups induces an embedding of their coset trees. -/
def diagramCosetGraphEmbedding : cosetGraph c l ↪g cosetGraph c' l' :=
  cosetGraphEmbedding (map c l c' l' fC fP fE hC hP)
    (fun g => (map_mem_center_iff c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP g).mpr)
    (fun i g => (map_mem_leaf_iff c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP i g).mpr)
    (fun g => (map_mem_center_iff c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP g).mp)
    (fun i g => (map_mem_leaf_iff c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP i g).mp)

@[simp] theorem diagramCosetGraphEmbedding_central (x : StarAmalgam c l) :
    diagramCosetGraphEmbedding c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP
        (centralCoset c l x) =
      centralCoset c' l' (map c l c' l' fC fP fE hC hP x) := rfl

@[simp] theorem diagramCosetGraphEmbedding_leaf (i : ι) (x : StarAmalgam c l) :
    diagramCosetGraphEmbedding c l c' l' fC fP fE hC hP hc hl hc' hl' hfC hfP hfE hrC hrP
        (leafCoset c l i x) =
      leafCoset c' l' i (map c l c' l' fC fP fE hC hP x) := rfl

end DiagramCosetMap

end RamseyGroups.Transfer.StarAmalgam
