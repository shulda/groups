module

public import Groups.Transfer.CosetVisitMaps
public import Groups.Transfer.StarVisitValues

@[expose] public section

/-! A syllable from a profile sub-star gives a path of visits in the full star. -/

namespace RamseyGroups.SubgroupProfile.StarData

open Transfer StarAmalgam

universe u v w

variable {ι : Type v} {J : Type w} {G C D : Type u} [Group G] [Group C] [Group D]
variable {p : J → SubgroupProfile G D} {edge : J}
variable (s : StarData (ι := ι) (C := C) p edge)

abbrev SmallVisit (j : J) := CosetVisit (s.smallCenterAttach j) (s.smallLeafAttach j)

/-- Embed a sub-star vertex and translate it by the preceding product. -/
def translatedVertex (j : J) (g₀ : s.FullStar)
    (a : CosetVertex (s.smallCenterAttach j) (s.smallLeafAttach j)) : s.FullVertex :=
  translateVertex g₀ (s.smallCosetEmbedding j a)

theorem translatedVertex_injective (j : J) (g₀ : s.FullStar) :
    Function.Injective (s.translatedVertex j g₀) :=
  (translateVertex_injective g₀).comp (s.smallCosetEmbedding j).injective

/-- Translate both representatives of a visit along with its owner and ports. -/
def translatedVisit (j : J) (g₀ : s.FullStar) (v : s.SmallVisit j) : s.FullVisit :=
  v.map (s.translatedVertex j g₀) (fun g => g₀ * s.smallIntoFull j g)
    (by intro g; simp [translatedVertex])
    (by intro i g; simp [translatedVertex])

theorem translatedVisit_increment (j : J) (g₀ : s.FullStar) (v : s.SmallVisit j) :
    (s.translatedVisit j g₀ v).increment = s.smallIntoFull j v.increment :=
  s.mul_smallIntoFull_inv_mul j _ v.enter v.leave g₀ rfl

theorem translatedVisit_hasValue {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L)
    (j : J) (g₀ : s.FullStar) (v : s.SmallVisit j) :
    s.HasVisitValue (s.translatedVisit j g₀ v) (s.smallValue h hL j v.increment) := by
  have hm := v.increment_mem
  rcases hv : v.vertex with a | ⟨i, a⟩
  · rw [hv] at hm
    change v.increment ∈ (center (s.smallCenterAttach j) (s.smallLeafAttach j)).range at hm
    obtain ⟨c, hc⟩ := hm
    have ht : ∃ b, (s.translatedVisit j g₀ v).vertex = .inl b := by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep a
      change v.vertex = centralCoset _ _ g at hv
      change ∃ b, s.translatedVertex j g₀ v.vertex = .inl b
      rw [hv]
      exact ⟨_, by simp [translatedVertex]; rfl⟩
    obtain ⟨b, hb⟩ := ht
    rw [HasVisitValue, hb]
    refine ⟨c, ?_, ?_⟩
    · rw [s.translatedVisit_increment, ← hc, s.smallIntoFull_center]
    · rw [← hc, s.smallValue_center]
  · rw [hv] at hm
    change v.increment ∈ (leaf (s.smallCenterAttach j) (s.smallLeafAttach j) i).range at hm
    obtain ⟨x, hx⟩ := hm
    have ht : ∃ b, (s.translatedVisit j g₀ v).vertex = .inr ⟨i, b⟩ := by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep a
      change v.vertex = leafCoset _ _ i g at hv
      change ∃ b, s.translatedVertex j g₀ v.vertex = .inr ⟨i, b⟩
      rw [hv]
      exact ⟨_, by simp [translatedVertex]; rfl⟩
    obtain ⟨b, hb⟩ := ht
    rw [HasVisitValue, hb]
    refine ⟨⟨j, x⟩, ?_, ?_⟩
    · change s.fullLeaf i (x : G) = _
      rw [s.translatedVisit_increment, ← hx, s.smallIntoFull_leaf]
    · change (p j).value x = _
      rw [← hx, s.smallValue_leaf]

/-- A translated syllable connects its two central junctions, visits each
owner at most once, and multiplies to the syllable's target value. -/
theorem exists_translatedCosetVisits {L : ℕ} (h : ReflectsProducts p L) (hL : 2 ≤ L)
    (j : J) (g₀ : s.FullStar) (x : s.SmallStar j) :
    ∃ vs : List (s.FullVisit × D), vs ≠ [] ∧
      (vs.map fun v => v.1.vertex).Nodup ∧
      (∀ v ∈ vs.head?, v.1.enter = g₀ ∧ v.1.incoming = none) ∧
      (∀ v ∈ vs.getLast?, v.1.leave = g₀ * s.smallIntoFull j x ∧ v.1.outgoing = none) ∧
      vs.IsChain (fun v w => v.1.leave = w.1.enter ∧ v.1.outgoing = w.1.incoming) ∧
      (∀ v ∈ vs, v.1.incoming = none → v.1.vertex = s.fullCentralCoset v.1.enter) ∧
      (∀ v ∈ vs, v.1.outgoing = none → v.1.vertex = s.fullCentralCoset v.1.leave) ∧
      (vs.map Prod.snd).prod = s.smallValue h hL j x ∧
      ∀ v ∈ vs, s.HasVisitValue v.1 v.2 := by
  let c := s.smallCenterAttach j
  let l := s.smallLeafAttach j
  obtain ⟨walk, hwalk⟩ := (cosetGraph_connected c l).exists_isPath
    (centralCoset c l 1) (centralCoset c l x)
  obtain ⟨visits, hsupport, hhead, hlast, hchain, hin, hout, hprod⟩ :=
    exists_cosetVisits walk 1 x rfl rfl
  let f (v : s.SmallVisit j) : s.FullVisit × D :=
    (s.translatedVisit j g₀ v, s.smallValue h hL j v.increment)
  refine ⟨visits.map f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    have hnil : visits = [] := List.map_eq_nil_iff.mp hp
    exact walk.support_ne_nil (by simpa [hnil] using hsupport.symm)
  · rw [List.map_map]
    change (visits.map (s.translatedVertex j g₀ ∘ CosetVisit.vertex)).Nodup
    rw [← List.map_map, hsupport]
    exact hwalk.support_nodup.map (s.translatedVertex_injective j g₀)
  · intro v hv
    rw [List.head?_map] at hv
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hv
    obtain ⟨h₁, h₂⟩ := hhead a ha
    change g₀ * s.smallIntoFull j a.enter = g₀ ∧ a.incoming.map _ = none
    simp [h₁, h₂]
  · intro v hv
    rw [List.getLast?_map] at hv
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hv
    obtain ⟨h₁, h₂⟩ := hlast a ha
    change g₀ * s.smallIntoFull j a.leave = g₀ * s.smallIntoFull j x ∧
      a.outgoing.map _ = none
    simp [h₁, h₂]
  · apply (List.isChain_map f).mpr
    apply hchain.imp
    intro a b hab
    change g₀ * s.smallIntoFull j a.leave = g₀ * s.smallIntoFull j b.enter ∧
      a.outgoing.map _ = b.incoming.map _
    rw [hab.1, hab.2]
    exact ⟨rfl, rfl⟩
  · intro v hv hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    change a.incoming.map _ = none at hn
    obtain ⟨h₁, h₂⟩ := hin a ha (Option.map_eq_none_iff.mp hn)
    change s.translatedVertex j g₀ a.vertex =
      s.fullCentralCoset (g₀ * s.smallIntoFull j a.enter)
    rw [h₁, h₂]
    simp [translatedVertex, c, l]
  · intro v hv hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    change a.outgoing.map _ = none at hn
    obtain ⟨h₁, h₂⟩ := hout a ha (Option.map_eq_none_iff.mp hn)
    change s.translatedVertex j g₀ a.vertex =
      s.fullCentralCoset (g₀ * s.smallIntoFull j a.leave)
    rw [h₁, h₂]
    simp [translatedVertex, c, l]
  · rw [List.map_map]
    simpa [f, Function.comp_def] using hprod (s.smallValue h hL j)
  · intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact s.translatedVisit_hasValue h hL j g₀ a

end RamseyGroups.SubgroupProfile.StarData
