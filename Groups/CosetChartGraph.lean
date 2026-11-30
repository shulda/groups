module

public import Groups.CosetOverlaps
public import Groups.FreeExtension

@[expose] public section

namespace RamseyGroups.CosetPoint

universe u v w z

/-- On the full coset lift, co-occurrence in a lifted chart is exactly
base-graph adjacency with a common position. -/
theorem chartGraph_chartAt_eq {J : Type u} {B : Type v} {X : Type w} {G : Type z}
    [Group G] {H : X → Subgroup G} (chart : J → (B ↪ X)) :
    chartGraph (fun jg : J × G => chartAt (H := H) (chart jg.1) jg.2) =
      graph (chartGraph chart) := by
  ext x y
  constructor
  · rintro ⟨hne, ⟨j, g⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have hex : x = ofPosition (chart j a) g := ha.symm
    have hey : y = ofPosition (chart j b) g := hb.symm
    have hn : chart j a ≠ chart j b := fun he => hne (hex.trans (he ▸ hey.symm))
    exact ⟨⟨by rw [hex, hey]; exact hn, j,
      ⟨a, congrArg vertex ha⟩, ⟨b, congrArg vertex hb⟩⟩,
      ⟨g, hex.symm ▸ mem_at (chart j a) g, hey.symm ▸ mem_at (chart j b) g⟩⟩
  · rintro ⟨⟨hne, j, ⟨a, ha⟩, ⟨b, hb⟩⟩, g, hgx, hgy⟩
    exact ⟨fun he => hne (congrArg vertex he), ⟨j, g⟩,
      ⟨a, by
        change ofPosition (chart j a) g = x
        rw [ha]
        exact (x.eq_at_of_mem hgx).symm⟩,
      ⟨b, by
        change ofPosition (chart j b) g = y
        rw [hb]
        exact (y.eq_at_of_mem hgy).symm⟩⟩

end RamseyGroups.CosetPoint
