module

public import Groups.Development.FillPolygon
public import Groups.Development.StarExcision

@[expose] public section

namespace RamseyGroups.MultiplicationTables.LabelledMap.PartialStarExcision

open DartMap Equiv.Perm

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}
variable {A B : Type z} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {M : LabelledMap T A} {d : A}

/-- Once all spokes have been removed, the inward link sides, in reverse
rotation order, enumerate the entire new polygonal face. -/
theorem exists_polygon_boundary (S : M.PartialStarExcision d (M.linkSpokes d).toFinset B)
    (hd : M.Interior d) (hne : M.linkSpokes d ≠ []) :
    ∃ side : A → B, (∀ a ∈ M.linkSpokes d, S.embed (side a) = M.inwardSide a) ∧
      FaceBoundary S.face ((M.linkSpokes d).reverse.map side) := by
  classical
  obtain ⟨default, _⟩ := S.inward_survives hd (SameCycle.refl M.rotation d)
  let l := M.linkSpokes d
  let side (a : A) : B :=
    if h : a ∈ l then Classical.choose (S.inward_survives hd (M.linkSpokes_cycle h)) else default
  have embed_side (a : A) (ha : a ∈ l) : S.embed (side a) = M.inwardSide a := by
    change S.embed (if h : a ∈ l then
      Classical.choose (S.inward_survives hd (M.linkSpokes_cycle h)) else default) = _
    rw [dite_eq_left ha]
    exact Classical.choose_spec (S.inward_survives hd (M.linkSpokes_cycle ha))
  have step (a b : A) (ha : a ∈ l) (hb : b ∈ l)
      (hab : M.rotation b = a) : S.face (side a) = side b := by
    apply S.embed.injective
    rw [S.face_boundary a (M.linkSpokes_cycle ha) (side a) (embed_side a ha),
      ite_eq_left (List.mem_toFinset.mpr ha), ← hab, M.rotation.symm_apply_apply, embed_side b hb]
  have hrev : l.reverse.IsChain (fun a b => M.rotation b = a) :=
    List.isChain_reverse.mpr (M.linkSpokes_rotation_chain d)
  refine ⟨side, embed_side, ⟨?_, ?_, ?_, ?_⟩⟩
  · have hn : l.reverse.Nodup := List.nodup_reverse.mpr (M.linkSpokes_nodup d)
    refine List.Nodup.map_on ?_ hn
    intro a ha b hb he
    have hinward := (embed_side a (List.mem_reverse.mp ha)).symm.trans
      ((congrArg S.embed he).trans (embed_side b (List.mem_reverse.mp hb)))
    exact M.linkSide_injective (M.flip.injective hinward)
  · intro he
    exact hne (List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp he))
  · rw [List.isChain_map]
    exact hrev.imp_of_mem_imp (fun a b ha hb => step a b (List.mem_reverse.mp ha) (List.mem_reverse.mp hb))
  · intro x hx y hy
    rw [List.getLast?_map, List.getLast?_reverse] at hx
    rw [List.head?_map, List.head?_reverse] at hy
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hy
    apply step a b (List.mem_of_mem_head? ha) (List.mem_of_mem_getLast? hb)
    have hhead : l.head hne = a := List.head_of_mem_head? ha
    have hlast : l.getLast hne = b := List.getLast_of_mem_getLast? hb
    rw [← hhead, ← hlast]
    exact M.linkSpokes_rotation_close d hne

/-- The only surviving darts from star faces are the inward link sides. -/
theorem exterior_of_not_mem_polygon (S : M.PartialStarExcision d (M.linkSpokes d).toFinset B)
    (hd : M.Interior d) (side : A → B)
    (hside : ∀ a ∈ M.linkSpokes d, S.embed (side a) = M.inwardSide a)
    {x : B} (hx : x ∉ (M.linkSpokes d).reverse.map side) :
    ∀ a, M.rotation.SameCycle d a → ¬ M.face.SameCycle (M.flip a) (S.embed x) := by
  intro a ha hax
  obtain ⟨h₁, h₂⟩ := (S.survives _).mp ⟨x, rfl⟩
  rcases (M.star_face_iff hd).mp ⟨a, ha, hax⟩ with h | h | ⟨b, hb, he⟩
  · exact h₁ (List.mem_toFinset.mpr (M.mem_linkSpokes_of_cycle hd h))
  · exact h₂ (List.mem_toFinset.mpr (M.mem_linkSpokes_of_cycle hd h))
  · have hm := M.mem_linkSpokes_of_cycle hd hb
    have he' : x = side b := S.embed.injective (he.trans (hside b hm).symm)
    exact hx (List.mem_map.mpr ⟨b, List.mem_reverse.mpr hm, he'.symm⟩)

/-- Every step of an exterior face survives under the excision embedding. -/
theorem face_pow_exterior {removed : Finset A} (S : M.PartialStarExcision d removed B)
    (x : B) (hx : ∀ a, M.rotation.SameCycle d a → ¬ M.face.SameCycle (M.flip a) (S.embed x))
    (n : ℕ) :
    S.embed ((S.face ^ n) x) = (M.face ^ n) (S.embed x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, pow_succ', mul_apply, S.face_old _ _, ih]
    intro a ha hm
    rw [ih] at hm
    exact hx a ha (sameCycle_pow_right.mp hm)

/-- Excision preserves every exterior face orbit. -/
theorem face_sameCycle_exterior {removed : Finset A} (S : M.PartialStarExcision d removed B)
    {x y : B} (hx : ∀ a, M.rotation.SameCycle d a → ¬ M.face.SameCycle (M.flip a) (S.embed x)) :
    S.face.SameCycle x y ↔ M.face.SameCycle (S.embed x) (S.embed y) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast, ← S.face_pow_exterior x hx n, hn]⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast]; exact S.embed.injective ((S.face_pow_exterior x hx n).trans hn)⟩

/-- The marked cap survives any stage of the excision with its original
successors and inverse labels. -/
theorem cap_survives {removed : Finset A} (S : M.PartialStarExcision d removed B)
    (hd : M.Interior d) :
    ∃ c : B, S.embed c = M.cap ∧
      (∀ a, M.rotation.SameCycle d a → ¬ M.face.SameCycle (M.flip a) (S.embed c)) ∧
      S.face c ≠ c ∧ S.face (S.face c) = c ∧
      M.label (S.embed c) ≠ T.inverseLabel (M.label (S.embed (S.face c))) := by
  have hcap : M.cap ∉ removed := fun h =>
    (M.spoke_off_cap hd (S.removed_spokes _ h)).1 SameCycle.rfl
  have hcapFlip : M.flip M.cap ∉ removed := fun h =>
    (M.spoke_off_cap hd (S.removed_spokes _ h)).2 (by rw [M.flip_involutive])
  obtain ⟨c, hc⟩ := (S.survives _).mpr ⟨hcap, hcapFlip⟩
  have hcExterior (a) (ha : M.rotation.SameCycle d a) :
      ¬ M.face.SameCycle (M.flip a) (S.embed c) := by
    rw [hc]
    exact fun h => hd a ha h.symm
  have hfirst := S.face_pow_exterior c hcExterior 1
  have hsecond := S.face_pow_exterior c hcExterior 2
  change S.embed (S.face c) = M.face (S.embed c) at hfirst
  change S.embed (S.face (S.face c)) = M.face (M.face (S.embed c)) at hsecond
  refine ⟨c, hc, hcExterior, ?_, ?_, ?_⟩
  · intro he
    apply M.cap_ne
    simpa only [he, hc] using hfirst.symm
  · apply S.embed.injective
    rw [hsecond, hc, M.cap_period]
  · rw [hfirst, hc]
    exact M.cap_different

/-- The boundary inherits the reverse of the difference of the original
spoke labels. -/
theorem inwardSide_label {removed : Finset A} (S : M.PartialStarExcision d removed B)
    (hd : M.Interior d) {a : A} (ha : M.rotation.SameCycle d a)
    {x : B} (hx : S.embed x = M.inwardSide a)
    (share : T.SharesTable (M.label a) (M.label (M.rotation a))) :
    M.label (S.embed x) = T.inverseLabel (T.difference share) := by
  obtain ⟨_, he⟩ := M.linkSide_label hd ha
  rw [hx, inwardSide, M.flip_label, he]

/-- In a simple link, the terminal vertices of distinct inward sides
remain distinct in the excised map. -/
theorem inwardSide_targets_distinct {removed : Finset A}
    (S : M.PartialStarExcision d removed B) (hd : M.Interior d)
    (simple : ∀ a b, M.rotation.SameCycle d a → M.rotation.SameCycle d b →
      M.rotation.SameCycle (M.flip a) (M.flip b) → a = b)
    {a b : A} (ha : M.rotation.SameCycle d a) (hb : M.rotation.SameCycle d b)
    (hne : a ≠ b) {x y : B} (hx : S.embed x = M.inwardSide a) (hy : S.embed y = M.inwardSide b) :
    ¬ (S.face * S.flip).SameCycle (S.flip x) (S.flip y) := by
  intro he
  have hr := (S.rotation_sameCycle _ _).mp he
  rw [S.flip_old, S.flip_old, hx, hy, inwardSide, inwardSide,
    M.flip_involutive, M.flip_involutive] at hr
  exact hne (simple a b ha hb ((M.linkSide_start hd ha).trans
    (hr.trans (M.linkSide_start hd hb).symm)))

/-- Regard the excised map as a labelled map with one unfilled polygon;
all other faces retain their labels and shapes. -/
noncomputable def openPolygon (S : M.PartialStarExcision d (M.linkSpokes d).toFinset B)
    (hd : M.Interior d) (side : A → B)
    (hside : ∀ a ∈ M.linkSpokes d, S.embed (side a) = M.inwardSide a)
    (hboundary : FaceBoundary S.face ((M.linkSpokes d).reverse.map side)) :
    OpenPolygonMap T B ((M.linkSpokes d).reverse.map side) := by
  let c := Classical.choose (S.cap_survives hd)
  have hc := Classical.choose_spec (S.cap_survives hd)
  have hcEx : c ∉ (M.linkSpokes d).reverse.map side := by
    intro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    have ha' := List.mem_reverse.mp ha
    have hs : S.embed c = M.inwardSide a := (congrArg S.embed he).symm.trans (hside a ha')
    have har := M.linkSpokes_cycle ha'
    have hstar : ∃ t, M.rotation.SameCycle d t ∧ M.face.SameCycle (M.flip t) (S.embed c) :=
      (M.star_face_iff hd).mpr (.inr (.inr ⟨a, har, hs⟩))
    obtain ⟨t, ht, hface⟩ := hstar
    exact hc.2.1 t ht hface
  refine {
    flip := S.flip
    face := S.face
    flip_involutive := S.flip_involutive
    flip_ne := S.flip_ne
    connected := S.connected
    spherical := S.spherical
    loopless := S.loopless
    label := fun x => M.label (S.embed x)
    flip_label := fun x => by rw [S.flip_old, M.flip_label]
    cap := c
    cap_ne := hc.2.2.1
    cap_period := hc.2.2.2.1
    cap_different := hc.2.2.2.2
    boundary_spec := hboundary
    cap_exterior := hcEx
    triangle_exterior := ?_
  }
  intro x hxcap hx
  have hex := S.exterior_of_not_mem_polygon hd side hside hx
  have hnocap : ¬ M.face.SameCycle M.cap (S.embed x) := fun h =>
    hxcap ((S.face_sameCycle_exterior hc.2.1).mpr (hc.1.symm ▸ h))
  have ht := M.triangle (S.embed x) hnocap
  have h₁ : S.embed (S.face x) = M.face (S.embed x) := S.face_pow_exterior x hex 1
  have h₂ : S.embed (S.face (S.face x)) = M.face (M.face (S.embed x)) := S.face_pow_exterior x hex 2
  have h₃ : S.embed (S.face (S.face (S.face x))) = M.face (M.face (M.face (S.embed x))) :=
    S.face_pow_exterior x hex 3
  refine ⟨S.embed.injective (h₃.trans ht.1),
    fun he => ht.2.1 (h₁.symm.trans (congrArg S.embed he)), ?_⟩
  rw [h₁, h₂]
  exact ht.2.2

end RamseyGroups.MultiplicationTables.LabelledMap.PartialStarExcision
