module

public import Groups.Transfer.ProfileStar
public import Groups.Transfer.CosetTreeMap

@[expose] public section

/-! The sub-star of each subgroup profile has its own embedded coset tree. -/

namespace RamseyGroups.SubgroupProfile.StarData

open Transfer

universe u v w

variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable {p : J → SubgroupProfile G D} {edge : J}
variable (s : StarData (ι := ι) (C := C) p edge)

theorem smallCenter_reflects (j : J) (i : ι) (x : s.centerGroup j) :
    (x : C) ∈ (s.attach i).range → x ∈ (s.smallCenterAttach j i).range := by
  rintro ⟨y, hy⟩
  have hym : y ∈ (s.centerGroup j).comap (s.attach i) := by
    change s.attach i y ∈ s.centerGroup j
    rw [hy]
    exact x.2
  rw [s.edgeComap j i] at hym
  exact ⟨⟨y, hym⟩, Subtype.ext hy⟩

theorem smallLeaf_reflects (j : J) (i : ι) (x : (p j).domain) :
    (x : G) ∈ (p edge).domain.subtype.range → x ∈ (s.smallLeafAttach j i).range := by
  rintro ⟨y, hy⟩
  have hym : y ∈ s.SmallEdge j := by
    change (y : G) ∈ (p j).domain
    change (y : G) = (x : G) at hy
    rw [hy]
    exact x.2
  exact ⟨⟨y, hym⟩, Subtype.ext hy⟩

/-- The coset tree of a profile sub-star embeds in that of the full star. -/
def smallCosetEmbedding (j : J) :
    StarAmalgam.cosetGraph (s.smallCenterAttach j) (s.smallLeafAttach j) ↪g
      StarAmalgam.cosetGraph s.attach (fun _ => (p edge).domain.subtype) := by
  apply StarAmalgam.diagramCosetGraphEmbedding _ _ _ _
    (s.centerGroup j).subtype (fun _ => (p j).domain.subtype) (fun _ => (s.SmallEdge j).subtype)
  · exact fun _ => MonoidHom.ext fun _ => rfl
  · exact fun _ => MonoidHom.ext fun _ => rfl
  · exact s.smallCenterAttach_injective j
  · exact s.smallLeafAttach_injective j
  · exact s.attach_inj
  · exact fun _ => (p edge).domain.subtype_injective
  · exact (s.centerGroup j).subtype_injective
  · exact fun _ => (p j).domain.subtype_injective
  · exact fun _ => (s.SmallEdge j).subtype_injective
  · exact smallCenter_reflects s j
  · exact smallLeaf_reflects s j

@[simp] theorem smallCosetEmbedding_center (j : J) (x : s.SmallStar j) :
    s.smallCosetEmbedding j (StarAmalgam.centralCoset (s.smallCenterAttach j) (s.smallLeafAttach j) x) =
      StarAmalgam.centralCoset s.attach (fun _ => (p edge).domain.subtype) (s.smallIntoFull j x) := rfl

@[simp] theorem smallCosetEmbedding_leaf (j : J) (i : ι) (x : s.SmallStar j) :
    s.smallCosetEmbedding j (StarAmalgam.leafCoset (s.smallCenterAttach j) (s.smallLeafAttach j) i x) =
      StarAmalgam.leafCoset s.attach (fun _ => (p edge).domain.subtype) i (s.smallIntoFull j x) := rfl

end RamseyGroups.SubgroupProfile.StarData
