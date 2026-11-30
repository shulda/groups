module

public import Groups.CosetOverlaps

@[expose] public section

namespace RamseyGroups

open scoped Pointwise

universe u v w z

namespace CosetPoint

variable {X : Type v} {G : Type u} [Group G] {H : X → Subgroup G}

/-- A position retains the left or the right side of the separation. -/
def selectedSide (L R : Set X) (side : G → Bool) (g : G) : Set X :=
  if side g then L else R

/-- All lifts of the common part are kept. Outside the common part a point
is kept at exactly the positions of its selected side. -/
def prune (L R : Set X) (side : G → Bool) : Set (CosetPoint H) :=
  {z | z.vertex ∈ L ∩ R ∨ ∃ g ∈ z.positions, z.vertex ∈ selectedSide L R side g}

omit [Group G] in
theorem mem_selectedSide_of_common {L R : Set X} {side : G → Bool}
    {x : X} {g : G} (h : x ∈ L ∩ R) : x ∈ selectedSide L R side g := by
  cases hs : side g
  · simpa only [selectedSide, hs, Bool.false_eq_true, ite_false] using h.2
  · simpa only [selectedSide, hs, ite_true] using h.1

theorem mem_prune_ofPosition_iff {L R : Set X} {side : G → Bool}
    (htriv : ∀ ⦃x⦄, x ∉ L ∩ R → H x = ⊥) {x : X} {g : G} :
    ofPosition (H := H) x g ∈ prune L R side ↔ x ∈ selectedSide L R side g := by
  constructor
  · rintro (hc | ⟨b, hb, hs⟩)
    · exact mem_selectedSide_of_common hc
    · by_cases hc : x ∈ L ∩ R
      · exact mem_selectedSide_of_common hc
      · have hb' : g⁻¹ * b ∈ H x := (mem_leftCoset_iff g).1 hb
        rw [htriv hc, Subgroup.mem_bot] at hb'
        rwa [inv_mul_eq_one.mp hb']
  · intro hs
    exact Or.inr ⟨g, mem_at x g, hs⟩

/-- Kept vertices on opposite exclusive sides do not share a position. -/
theorem prune_no_crossing {L R : Set X} {side : G → Bool}
    (htriv : ∀ ⦃x⦄, x ∉ L ∩ R → H x = ⊥)
    {x y : CosetPoint H} (hx : x ∈ prune L R side) (hy : y ∈ prune L R side)
    (hxL : x.vertex ∈ L \ R) (hyR : y.vertex ∈ R \ L) :
    ¬ (x.positions ∩ y.positions).Nonempty := by
  rintro ⟨g, hgx, hgy⟩
  have hxs : x.vertex ∈ selectedSide L R side g :=
    (mem_prune_ofPosition_iff htriv).1 (x.eq_at_of_mem hgx ▸ hx)
  have hys : y.vertex ∈ selectedSide L R side g :=
    (mem_prune_ofPosition_iff htriv).1 (y.eq_at_of_mem hgy ▸ hy)
  cases hs : side g
  · exact hxL.2 (by simpa [selectedSide, hs] using hxs)
  · exact hyR.2 (by simpa [selectedSide, hs] using hys)

/-- Pulling the pruned set back through a chart gives precisely that chart's
trace on the selected side. -/
theorem chartAt_preimage_prune {B : Type w} (j : B ↪ X) {L R : Set X} {side : G → Bool}
    (htriv : ∀ ⦃x⦄, x ∉ L ∩ R → H x = ⊥) (g : G) :
    chartAt (H := H) j g ⁻¹' prune L R side = j ⁻¹' selectedSide L R side g :=
  Set.ext fun _ => mem_prune_ofPosition_iff htriv

/-- The selected subset of the full coset picture is closed on every chart. -/
theorem prune_is_closed {A : Type w} {B : Type z} {marks : Set (A ↪ B)}
    (j : B ↪ X) {L R : Set X} {side : G → Bool}
    (hL : AllowedOverlap.IsAllowedDomain marks (j ⁻¹' L))
    (hR : AllowedOverlap.IsAllowedDomain marks (j ⁻¹' R))
    (htriv : ∀ ⦃x⦄, x ∉ L ∩ R → H x = ⊥) (g : G) :
    AllowedOverlap.IsAllowedDomain marks (chartAt (H := H) j g ⁻¹' prune L R side) := by
  rw [chartAt_preimage_prune j htriv]
  cases hs : side g
  · simpa [selectedSide, hs] using hR
  · simpa [selectedSide, hs] using hL

/-- A chart from the selected side survives in the closed subset. -/
theorem chartAt_subset_prune {B : Type w} (j : B ↪ X) {L R : Set X} {side : G → Bool}
    {g : G} (hj : Set.range j ⊆ selectedSide L R side g) :
    Set.range (chartAt (H := H) j g) ⊆ prune L R side := by
  rintro z ⟨b, rfl⟩
  exact Or.inr ⟨g, mem_at (j b) g, hj ⟨b, rfl⟩⟩

/-- In particular, a kept short induced cycle cannot project to vertices on
both exclusive sides of the separation. -/
theorem pruned_cycle_avoids_crossing {L R : Set X} {side : G → Bool}
    (htriv : ∀ ⦃x⦄, x ∉ L ∩ R → H x = ⊥)
    {base : SimpleGraph X} (hthin : ∀ ⦃x y : X⦄, x ≠ y → ¬ base.Adj x y → H x ⊓ H y = ⊥)
    {family : Set (Set G)} {d n : Nat} [NeZero n] (hF : HasCosetContractions family d)
    (hfamily : ∀ x : CosetPoint H, x.positions ∈ family)
    (hn : n = 4 ∨ n = 5) (hnd : n ≤ d) (cycle : Fin n ↪ CosetPoint H)
    (hcycle : ∀ i j, (graph base).Adj (cycle i) (cycle j) ↔ CyclicAdjacent i j)
    (hkeep : ∀ i, cycle i ∈ prune L R side) {i j : Fin n}
    (hleft : (cycle i).vertex ∈ L \ R) (hright : (cycle j).vertex ∈ R \ L) : False := by
  obtain ⟨g, hg, _, _⟩ := localize_short_coset_cycle
    (graphProjection base hthin) hF hfamily hn hnd cycle hcycle
  exact prune_no_crossing htriv (hkeep i) (hkeep j) hleft hright ⟨g, hg i, hg j⟩

end CosetPoint
end RamseyGroups
