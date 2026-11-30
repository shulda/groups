module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega

public section

/-!
# The metric on a chain of coset spaces

Edges join intersecting cosets of consecutive subgroups. The truncated
shortest-walk distance is invariant under left translation. A walk from the
first to the last layer that uses only forward steps witnesses membership in
the ordered subgroup product.
-/

namespace RamseyGroups.LayeredCosets

universe u

variable {G : Type u} [Group G] {n : ℕ} (H : Fin (n + 1) → Subgroup G)

/-- Vertices are left cosets tagged by the index of the subgroup. -/
abbrev Vertex := Σ i : Fin (n + 1), G ⧸ H i

/-- The vertex in layer `i` represented by the group identity. -/
def base (i : Fin (n + 1)) : Vertex H := ⟨i, QuotientGroup.mk (1 : G)⟩

/-- The left action on each coset space preserves the layer. -/
@[expose]
def translation : G →* Equiv.Perm (Vertex H) :=
  MulAction.toPermHom G (Vertex H)

@[simp] theorem translation_apply (g : G) (x : Vertex H) :
    translation H g x = g • x := rfl

theorem translation_base_eq (i : Fin (n + 1)) {g : G} (hg : g ∈ H i) :
    translation H g (base H i) = base H i := by
  simp only [translation_apply, base, Sigma.smul_mk, MulAction.Quotient.smul_mk,
    smul_eq_mul, mul_one]
  have h : (QuotientGroup.mk g : G ⧸ H i) = QuotientGroup.mk 1 :=
    QuotientGroup.eq.mpr (by simpa using (H i).inv_mem hg)
  rw [h]

private def Represents (x : Vertex H) (g : G) : Prop :=
  (QuotientGroup.mk g : G ⧸ H x.1) = x.2

private theorem represents_base (i : Fin (n + 1)) :
    Represents H (base H i) 1 := rfl

private theorem represents_translate (g : G) {x : Vertex H} {a : G} :
    Represents H x a → Represents H (translation H g x) (g * a) := by
  rcases x with ⟨i, x⟩
  intro ha
  change (QuotientGroup.mk (g * a) : G ⧸ H i) = g • x
  rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk]
  exact congrArg (g • ·) ha

/-- The graph joining intersecting cosets in successive layers. -/
private def cosetGraph : SimpleGraph (Vertex H) where
  Adj x y :=
    (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧
      ∃ g : G, Represents H x g ∧ Represents H y g
  symm := ⟨by
    rintro x y ⟨hl, g, hx, hy⟩
    exact ⟨hl.symm, g, hy, hx⟩⟩
  loopless := ⟨by
    intro x h
    rcases h.1 with h | h <;> omega⟩

private def translateGraph (g : G) : cosetGraph H →g cosetGraph H where
  toFun := translation H g
  map_rel' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hl, a, hx, hy⟩
    exact ⟨hl, g * a, represents_translate H g hx, represents_translate H g hy⟩

private theorem edist_translation_le (g : G) (x y : Vertex H) :
    (cosetGraph H).edist (translation H g x) (translation H g y) ≤ (cosetGraph H).edist x y := by
  change (cosetGraph H).edist (translateGraph H g x) (translateGraph H g y) ≤ _
  unfold SimpleGraph.edist
  apply le_iInf
  intro p
  refine iInf_le_of_le (p.map (translateGraph H g)) ?_
  rw [SimpleGraph.Walk.length_map]

/-- Distance in the coset graph, capped at the number of layers. -/
noncomputable def distance (x y : Vertex H) : ℕ :=
  (min ((n + 1 : ℕ) : ℕ∞) ((cosetGraph H).edist x y)).toNat

private theorem cast_distance (x y : Vertex H) :
    (distance H x y : ℕ∞) = min ((n + 1 : ℕ) : ℕ∞) ((cosetGraph H).edist x y) :=
  ENat.natCast_toNat <| ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_left _ _)

theorem distance_self (x : Vertex H) : distance H x x = 0 := by
  simp [distance]

theorem distance_eq_zero_iff (x y : Vertex H) : distance H x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ distance_self H x⟩
  by_contra hne
  have hp : (0 : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.succ_pos n
  have hmin := lt_min hp ((cosetGraph H).edist_pos_of_ne hne)
  simp only [← cast_distance H x y, h, Nat.cast_zero, lt_self_iff_false] at hmin

theorem distance_symm (x y : Vertex H) : distance H x y = distance H y x := by
  simp only [distance, SimpleGraph.edist_comm]

theorem distance_le (x y : Vertex H) : distance H x y ≤ n + 1 :=
  ENat.toNat_le_of_le_natCast (min_le_left _ _)

theorem distance_triangle (x y z : Vertex H) :
    distance H x z ≤ distance H x y + distance H y z := by
  apply ENat.toNat_le_of_le_natCast
  rw [Nat.cast_add (distance H x y) (distance H y z), cast_distance, cast_distance]
  by_cases hxy : ((n + 1 : ℕ) : ℕ∞) ≤ (cosetGraph H).edist x y
  · rw [min_eq_left hxy]
    exact (min_le_left _ _).trans le_self_add
  by_cases hyz : ((n + 1 : ℕ) : ℕ∞) ≤ (cosetGraph H).edist y z
  · rw [min_eq_left hyz]
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right (le_of_not_ge hxy), min_eq_right (le_of_not_ge hyz)]
  exact (min_le_right _ _).trans <| (cosetGraph H).edist_triangle

theorem distance_translation (g : G) (x y : Vertex H) :
    distance H (translation H g x) (translation H g y) = distance H x y := by
  have h₁ := edist_translation_le H g x y
  have h₂ := edist_translation_le H g⁻¹ (translation H g x) (translation H g y)
  simp only [translation_apply, ← mul_smul, inv_mul_cancel, one_smul] at h₂
  unfold distance
  rw [le_antisymm h₁ h₂]

theorem distance_base_succ (i : Fin n) :
    distance H (base H i.castSucc) (base H i.succ) = 1 := by
  have h : (cosetGraph H).Adj (base H i.castSucc) (base H i.succ) :=
    ⟨Or.inl rfl, 1, represents_base H i.castSucc, represents_base H i.succ⟩
  unfold distance
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr h]
  have hone : (1 : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  rw [min_eq_right hone, ENat.toNat_one]

private theorem walk_length_ge {x y : Vertex H} (p : (cosetGraph H).Walk x y) :
    y.1.val ≤ x.1.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hlevels := h.1
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem ascending_walk_product {a b : Vertex H} (p : (cosetGraph H).Walk a b)
    (hlen : b.1.val = a.1.val + p.length) {x y : G}
    (hx : Represents H a x) (hy : Represents H b y) :
    ∃ f : Fin (p.length + 1) → G,
      (∀ i, f i ∈ H ⟨a.1.val + i.val,
        by have _hb := b.1.isLt; have hi := i.isLt; omega⟩) ∧
      x⁻¹ * y = (List.ofFn f).prod := by
  induction p generalizing x y with
  | nil =>
    have hxy := QuotientGroup.eq.mp (hx.trans hy.symm)
    refine ⟨fun _ => x⁻¹ * y, ?_, ?_⟩
    · intro i
      fin_cases i
      simpa using hxy
    · simp [List.ofFn_succ]
  | @cons a c b h p ih =>
    have hbound := walk_length_ge H p
    have hlevels := h.1
    simp only [SimpleGraph.Walk.length_cons] at hlen
    have hc : c.1.val = a.1.val + 1 := by omega
    obtain ⟨z, hza, hzc⟩ := h.2
    obtain ⟨f, hf, hprod⟩ := ih (by omega) hzc hy
    simp only [SimpleGraph.Walk.length_cons]
    refine ⟨Fin.cases (x⁻¹ * z) f, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using QuotientGroup.eq.mp (hx.trans hza.symm)
      · simp only [Fin.cases_succ]
        convert hf j using 1
        exact congrArg H (Fin.ext (by simp only [Fin.val_succ]; omega))
    · rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cases_zero, Fin.cases_succ, ← hprod]
      simp [mul_assoc]

/-- At opposite ends of the coset chain, a point outside the subgroup
product has distance equal to the full truncation bound. -/
theorem distance_eq_of_not_mem_product (g : G)
    (hg : ¬∃ h : (i : Fin (n + 1)) → H i,
      g = (List.ofFn fun i => (h i).val).prod) :
    distance H (base H 0) (translation H g (base H (Fin.last n))) = n + 1 := by
  let a := base H 0
  let b := translation H g (base H (Fin.last n))
  have ha : a.1.val = 0 := rfl
  have hb : b.1.val = n := rfl
  change distance H a b = n + 1
  apply le_antisymm (distance_le H a b)
  by_contra! hsmall
  have hsmall' : (min ((n + 1 : ℕ) : ℕ∞) ((cosetGraph H).edist a b)) <
      ((n + 1 : ℕ) : ℕ∞) := by
    rw [← cast_distance]
    exact_mod_cast hsmall
  have hedist : (cosetGraph H).edist a b < ((n + 1 : ℕ) : ℕ∞) := by
    by_contra! hc
    rw [min_eq_left hc] at hsmall'
    exact (lt_irrefl _ hsmall')
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top <|
    ne_top_of_lt hedist
  have hp' : p.length < n + 1 := by
    exact_mod_cast hp ▸ hedist
  have hge := walk_length_ge H p
  have hlen : b.1.val = a.1.val + p.length := by omega
  have hx : Represents H a 1 := represents_base H 0
  have hy : Represents H b g := by
    simpa only [mul_one] using represents_translate H g (represents_base H (Fin.last n))
  obtain ⟨f, hf, hprod⟩ := ascending_walk_product H p hlen hx hy
  have hlength : p.length = n := by omega
  apply hg
  let h (i : Fin (n + 1)) : H i :=
    ⟨f (Fin.cast (congrArg (· + 1) hlength.symm) i), by
      simpa [ha] using hf (Fin.cast (congrArg (· + 1) hlength.symm) i)⟩
  refine ⟨h, ?_⟩
  exact (by simpa only [inv_one, one_mul] using hprod : g = (List.ofFn f).prod).trans <|
    congrArg List.prod (List.ofFn_congr (congrArg (· + 1) hlength) f)

end RamseyGroups.LayeredCosets
