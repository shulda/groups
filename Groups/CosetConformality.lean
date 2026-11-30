module

public import Groups.CosetLift
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace RamseyGroups

open scoped Pointwise

universe u v w z

/-- Pairwise intersecting triples in this family have a common point. -/
def ThreeHelly {G : Type u} (family : Set (Set G)) : Prop :=
  ∀ ⦃A B C⦄, A ∈ family → B ∈ family → C ∈ family →
    (A ∩ B).Nonempty → (B ∩ C).Nonempty → (C ∩ A).Nonempty →
    ∃ g, g ∈ A ∧ g ∈ B ∧ g ∈ C

theorem threeHelly_of_coset_contractions {G : Type u} {family : Set (Set G)} {d : Nat}
    (hd : 3 ≤ d) (hF : HasCosetContractions family d) :
    ThreeHelly family := by
  intro A B C hA hB hC hAB hBC hCA
  let seq : Fin 3 → Set G := ![A, B, C]
  have hseq (i : Fin 3) : seq i ∈ family := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  have hnear (i : Fin 3) : ∃ g, g ∈ seq i ∧ g ∈ seq (i + 1) := by
    fin_cases i
    · exact hAB
    · exact hBC
    · exact hCA
  obtain ⟨i, g, hi, hj, hk⟩ := hF 3 (by decide) hd seq hseq hnear
  have hcover : ∀ p q : Fin 3, q = p ∨ q = p + 1 ∨ q = p + 1 + 1 := by decide
  have hall (j : Fin 3) : g ∈ seq j := by
    obtain (rfl | rfl | rfl) := hcover i j
    · exact hi
    · exact hj
    · exact hk
  exact ⟨g, hall 0, hall 1, hall 2⟩

/-- Nonempty pairwise intersecting finite families have a common point when
the family is three-Helly and closed under nonempty binary intersections. -/
theorem finite_helly_of_inter {G : Type u} {family : Set (Set G)}
    (hnonempty : ∀ ⦃A⦄, A ∈ family → A.Nonempty)
    (hinter : ∀ ⦃A B⦄, A ∈ family → B ∈ family → (A ∩ B).Nonempty → A ∩ B ∈ family)
    (hthree : ThreeHelly family)
    (L : List (Set G)) (hL : ∀ A ∈ L, A ∈ family)
    (hpair : L.Pairwise (fun A B => (A ∩ B).Nonempty))
    (hne : L ≠ []) : ∃ g, ∀ A ∈ L, g ∈ A := by
  match L with
  | [] => exact (hne rfl).elim
  | [A] =>
      obtain ⟨g, hg⟩ := hnonempty (hL A (by simp))
      exact ⟨g, fun B hB => by simpa only [List.mem_singleton.mp hB] using hg⟩
  | A :: B :: tail =>
      have hA := hL A (by simp)
      have hB := hL B (by simp)
      have hhead := (List.pairwise_cons.mp hpair).1
      have hnext := List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2
      have hAB : (A ∩ B).Nonempty := hhead B (by simp)
      have hmerged : ∀ C ∈ (A ∩ B) :: tail, C ∈ family := by
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hC
        · exact hinter hA hB hAB
        · exact hL C (by simp [hC])
      have hpairMerged : ((A ∩ B) :: tail).Pairwise (fun C D => (C ∩ D).Nonempty) := by
        apply List.pairwise_cons.mpr
        refine ⟨?_, hnext.2⟩
        intro C hC
        have hcf := hL C (by simp [hC])
        have hAC := hhead C (by simp [hC])
        obtain ⟨g, hgA, hgB, hgC⟩ := hthree hA hB hcf hAB (hnext.1 C hC)
          (Set.inter_comm A C ▸ hAC)
        exact ⟨g, ⟨hgA, hgB⟩, hgC⟩
      obtain ⟨g, hg⟩ := finite_helly_of_inter hnonempty hinter hthree
        ((A ∩ B) :: tail) hmerged hpairMerged (by simp)
      have hgAB := hg (A ∩ B) (by simp)
      refine ⟨g, fun C hC => ?_⟩
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hgAB.1
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hgAB.2
      exact hg C (by simp [hC])
termination_by L.length

/-- All left cosets of the indexed subgroups. -/
def subgroupCosets {I : Type w} {G : Type u} [Group G]
    (groupOn : Set I → Subgroup G) : Set (Set G) :=
  {S | ∃ (D : Set I) (g : G), S = g • (groupOn D : Set G)}

theorem subgroupCosets_nonempty {I : Type w} {G : Type u} [Group G]
    {groupOn : Set I → Subgroup G} {C : Set G} (hC : C ∈ subgroupCosets groupOn) :
    C.Nonempty := by
  obtain ⟨D, g, rfl⟩ := hC
  exact ⟨g, mem_own_leftCoset (groupOn D).toSubmonoid g⟩

theorem subgroupCosets_inter {I : Type w} {G : Type u} [Group G]
    {groupOn : Set I → Subgroup G}
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    {C C' : Set G} (hC : C ∈ subgroupCosets groupOn) (hC' : C' ∈ subgroupCosets groupOn)
    (hn : (C ∩ C').Nonempty) : C ∩ C' ∈ subgroupCosets groupOn := by
  obtain ⟨D, a, rfl⟩ := hC
  obtain ⟨E, b, rfl⟩ := hC'
  obtain ⟨g, hgD, hgE⟩ := hn
  have hg1 := (leftCoset_eq_iff (groupOn D)).2 ((mem_leftCoset_iff a).1 hgD)
  have hg2 := (leftCoset_eq_iff (groupOn E)).2 ((mem_leftCoset_iff b).1 hgE)
  refine ⟨D ∩ E, g, ?_⟩
  ext x
  simp only [hg1, hg2, Set.mem_inter_iff, mem_leftCoset_iff, SetLike.mem_coe,
    ← hinter, Subgroup.mem_inf]

namespace CosetPoint

/-- Every nonempty clique of the full coset picture is contained in the lift
of a base clique at one position. -/
theorem clique_position {I : Type w} {X : Type v} {G : Type u} [Group G]
    (base : SimpleGraph X) (support : X → Set I) (groupOn : Set I → Subgroup G)
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    {d : Nat} (hd : 3 ≤ d) (hF : HasCosetContractions (subgroupCosets groupOn) d)
    (S : Finset (CosetPoint (groupOn ∘ support))) (hne : S.Nonempty)
    (hclique : (graph base).IsClique (S : Set (CosetPoint (groupOn ∘ support)))) :
    ∃ g, ∀ z ∈ S, g ∈ z.positions := by
  let L : List (Set G) := S.toList.map CosetPoint.positions
  have hL : ∀ C ∈ L, C ∈ subgroupCosets groupOn := by
    intro C hC
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hC
    obtain ⟨g, hg⟩ := z.isCoset
    exact ⟨support z.vertex, g, hg⟩
  have hpair : L.Pairwise (fun A B => (A ∩ B).Nonempty) := by
    apply List.pairwise_of_forall_mem_list
    intro A hA B hB
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hB
    by_cases hxy : x = y
    · subst y
      obtain ⟨g, hg⟩ := subgroupCosets_nonempty (hL (CosetPoint.positions x) hA)
      exact ⟨g, hg, hg⟩
    · exact (hclique (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy) hxy).2
  obtain ⟨z₀, hz₀⟩ := hne
  have hLne : L ≠ [] := by
    intro h
    have hz : z₀.positions ∈ L :=
      List.mem_map.mpr ⟨z₀, Finset.mem_toList.mpr hz₀, rfl⟩
    rw [h] at hz
    exact List.not_mem_nil hz
  obtain ⟨g, hg⟩ := finite_helly_of_inter
    (by intro A hA; exact subgroupCosets_nonempty hA)
    (by intro A B hA hB hAB; exact subgroupCosets_inter hinter hA hB hAB)
    (threeHelly_of_coset_contractions hd hF) L hL hpair hLne
  exact ⟨g, fun z hz => hg z.positions (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩)⟩

/-- Conformality passes from a base family of charts to its full coset picture. -/
theorem conformal_lift {I : Type w} {J : Type z} {X : Type v} {G : Type u} [Group G]
    (base : SimpleGraph X) (charts : J → Set X)
    (hbase : ∀ T : Finset X, T.Nonempty → base.IsClique (T : Set X) →
      ∃ j, (T : Set X) ⊆ charts j)
    (support : X → Set I) (groupOn : Set I → Subgroup G)
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    {d : Nat} (hd : 3 ≤ d) (hF : HasCosetContractions (subgroupCosets groupOn) d)
    (S : Finset (CosetPoint (groupOn ∘ support))) (hne : S.Nonempty)
    (hclique : (graph base).IsClique (S : Set (CosetPoint (groupOn ∘ support)))) :
    ∃ j g, ∀ z ∈ S, z.vertex ∈ charts j ∧ z = ofPosition z.vertex g := by
  classical
  obtain ⟨g, hg⟩ := clique_position base support groupOn hinter hd hF S hne hclique
  have hc : base.IsClique (S.image vertex : Set X) := by
    intro a ha b hb hneab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (hclique hx hy (fun he => hneab (congrArg vertex he))).1
  obtain ⟨j, hj⟩ := hbase (S.image vertex) (hne.image vertex) hc
  exact ⟨j, g, fun z hz => ⟨hj (Finset.mem_image_of_mem vertex hz), z.eq_at_of_mem (hg z hz)⟩⟩

end CosetPoint
end RamseyGroups
