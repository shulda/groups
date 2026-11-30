module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Gluing group-valued potentials along a tree

An inverse-compatible labeling of oriented tree edges always has a potential.
If local potentials are indexed by the tree vertices, and any pair of distinct
bags meet only at one point over their tree edge, translate each local
potential to make the pairwise identifications agree.
-/

namespace RamseyGroups
namespace Transfer

variable {V X D : Type*} [Group D] {T : SimpleGraph V}

private theorem exists_tree_potential (hT : T.IsTree) (a : T.Dart → D)
    (hrev : ∀ d, a d.symm = (a d)⁻¹) :
    ∃ f : V → D, ∀ d : T.Dart, f d.snd = f d.fst * a d := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  have lex (v : V) : ∃ w : T.Walk r v, w.IsPath := by
    obtain ⟨w⟩ := hT.connected r v
    exact ⟨w.bypass, w.bypass_isPath⟩
  choose w hw using lex
  let f (v : V) := ((w v).darts.map a).prod
  have next (d : T.Dart) (h : d.fst ∈ (w d.snd).support) :
      f d.snd = f d.fst * a d := by
    have hc := hT.isAcyclic.path_concat (hw d.fst) (hw d.snd) d.adj h
    change ((w d.snd).darts.map a).prod = ((w d.fst).darts.map a).prod * a d
    rw [hc, SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.map_append,
      List.prod_append]
    cases d
    simp
  refine ⟨f, fun d => ?_⟩
  by_cases h : d.fst ∈ (w d.snd).support
  · exact next d h
  · have h' : d.snd ∈ (w d.fst).support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (hw d.fst) (hw d.snd) d.adj h
    have hback : f d.fst = f d.snd * a d.symm := next d.symm h'
    rw [hback, hrev, mul_assoc, inv_mul_cancel, mul_one]

/-- A common potential can be obtained from coherent identifications of local
bags along the edges of a tree. A transition inside a bag is assigned the
ratio of the two local potentials, which then agrees with the global ratio. -/
theorem exists_glued_potential (hT : T.IsTree) (bag : V → Set X)
    (port : T.Dart → X) (port_symm : ∀ d, port d.symm = port d)
    (inter : ∀ ⦃i j x⦄, i ≠ j → x ∈ bag i → x ∈ bag j →
      ∃ h : T.Adj i j, x = port ⟨(i, j), h⟩)
    (localValue : V → X → D) :
    ∃ f : X → D, ∀ i x y, x ∈ bag i → y ∈ bag i →
      (f x)⁻¹ * f y = (localValue i x)⁻¹ * localValue i y := by
  classical
  let a (d : T.Dart) : D :=
    localValue d.fst (port d) * (localValue d.snd (port d))⁻¹
  have hrev : ∀ d, a d.symm = (a d)⁻¹ := by
    intro d
    simp [a, port_symm]
  obtain ⟨g, hg⟩ := exists_tree_potential hT a hrev
  let value (i : V) (x : X) := g i * localValue i x
  have agree {i j : V} {x : X} (hi : x ∈ bag i) (hj : x ∈ bag j) :
      value i x = value j x := by
    by_cases h : i = j
    · simp [h]
    · obtain ⟨hadj, rfl⟩ := inter h hi hj
      let d : T.Dart := ⟨(i, j), hadj⟩
      change g d.fst * localValue d.fst (port d) = g d.snd * localValue d.snd (port d)
      rw [hg d]
      simp [a, mul_assoc]
  let f (x : X) : D :=
    if h : ∃ i, x ∈ bag i then value h.choose x else 1
  have hf (i x) (hx : x ∈ bag i) : f x = value i x := by
    have ht : ∃ j, x ∈ bag j := ⟨i, hx⟩
    dsimp only [f]
    rw [dite_eq_left ht]
    exact agree ht.choose_spec hx
  refine ⟨f, ?_⟩
  intro i x y hx hy
  rw [hf i x hx, hf i y hy]
  simp [value, mul_assoc]

end Transfer
end RamseyGroups
