module

public import Groups.Development.LabelledMap
public import Groups.Development.Retriangulation

@[expose] public section

/-! The link of an interior vertex of a labelled triangular dart map. -/

namespace RamseyGroups.MultiplicationTables.LabelledMap

open Equiv.Perm

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}
variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

/-- Spokes in the cyclic order around their common source. -/
noncomputable def linkSpokes (d : A) : List A := M.rotation.toList d

/-- The boundary side directed from the target of one spoke to the target
of the next spoke. -/
def linkSide (a : A) : A := M.flip (M.face (M.rotation a))

theorem linkSide_start {d a : A} (hd : M.Interior d) (ha : M.rotation.SameCycle d a) :
    M.rotation.SameCycle (M.flip a) (M.linkSide a) := by
  have h := (M.triangle (M.flip a) (hd a ha)).1
  have he : M.rotation (M.linkSide a) = M.flip a := by
    change (M.face * M.flip) (M.flip (M.face (M.rotation a))) = M.flip a
    rw [mul_apply, M.flip_involutive]
    exact h
  exact sameCycle_apply_right.mp (he.symm ▸ SameCycle.rfl)

theorem linkSide_finish (a : A) :
    M.rotation.SameCycle (M.flip (M.rotation a)) (M.flip (M.linkSide a)) := by
  have he : M.rotation (M.flip (M.rotation a)) = M.flip (M.linkSide a) := by
    change M.face (M.flip (M.flip (M.rotation a))) =
      M.flip (M.flip (M.face (M.rotation a)))
    rw [M.flip_involutive, M.flip_involutive]
  exact he ▸ sameCycle_apply_right.mpr SameCycle.rfl

/-- The two outward spoke labels share a table, and their difference is
the label of the intervening side. -/
theorem linkSide_label {d a : A} (hd : M.Interior d) (ha : M.rotation.SameCycle d a) :
    ∃ h : T.SharesTable (M.label a) (M.label (M.rotation a)),
      M.label (M.linkSide a) = T.difference h := by
  obtain ⟨i, x, y, hx, hy, hxy⟩ := (M.triangle (M.flip a) (hd a ha)).2.2
  have hx' : T.entry i x⁻¹ = M.label a := by
    rw [← T.inverseLabel_entry, hx, M.flip_label, T.inverseLabel_inverseLabel]
  have hshare : T.SharesTable (M.label a) (M.label (M.rotation a)) :=
    ⟨i, x⁻¹, y, hx', hy⟩
  refine ⟨hshare, ?_⟩
  calc
    M.label (M.linkSide a) = T.entry i (x * y) := by
      rw [linkSide, M.flip_label, M.rotation_apply, ← hxy]
    _ = T.difference hshare := by
      rw [T.difference_entry hshare i x⁻¹ y hx' hy, inv_inv]

theorem rotation_ne_at_interior {d : A} (hd : M.Interior d) : M.rotation d ≠ d := by
  intro he
  have hfirst := M.linkSide_start hd (SameCycle.rfl : M.rotation.SameCycle d d)
  have hlast := M.linkSide_finish d
  rw [he] at hlast
  exact M.loopless (M.linkSide d) (hfirst.symm.trans hlast)

theorem linkSpokes_nodup (d : A) : (M.linkSpokes d).Nodup :=
  Equiv.Perm.nodup_toList _ _

theorem linkSpokes_cycle {d a : A} (ha : a ∈ M.linkSpokes d) : M.rotation.SameCycle d a :=
  (Equiv.Perm.mem_toList_iff.mp ha).1

theorem mem_linkSpokes_of_cycle {d a : A} (hd : M.Interior d) (ha : M.rotation.SameCycle d a) :
    a ∈ M.linkSpokes d :=
  Equiv.Perm.mem_toList_iff.mpr ⟨ha, Equiv.Perm.mem_support.mpr (M.rotation_ne_at_interior hd)⟩

theorem two_le_linkSpokes_length {d : A} (hd : M.Interior d) :
    2 ≤ (M.linkSpokes d).length :=
  Equiv.Perm.two_le_length_toList_iff_mem_support.mpr
    (Equiv.Perm.mem_support.mpr (M.rotation_ne_at_interior hd))

theorem linkSide_injective : Function.Injective M.linkSide :=
  M.flip.injective.comp (M.face.injective.comp M.rotation.injective)

/-- Neither endpoint of the link side is the centre of the star. -/
theorem linkSide_off_star {d a : A} (hd : M.Interior d)
    (ha : M.rotation.SameCycle d a) :
    ¬ M.rotation.SameCycle d (M.linkSide a) ∧
      ¬ M.rotation.SameCycle d (M.flip (M.linkSide a)) := by
  constructor
  · intro hs
    exact M.loopless a (ha.symm.trans (hs.trans (M.linkSide_start hd ha).symm))
  · intro hs
    exact M.loopless (M.rotation a)
      ((sameCycle_apply_right.mpr ha).symm.trans (hs.trans (M.linkSide_finish a).symm))

/-- Both orientations of an interior spoke are outside the cap face. -/
theorem spoke_off_cap {d a : A} (hd : M.Interior d) (ha : M.rotation.SameCycle d a) :
    ¬ M.face.SameCycle M.cap a ∧ ¬ M.face.SameCycle M.cap (M.flip a) := by
  refine ⟨?_, hd a ha⟩
  intro hc
  have hper : M.face (M.face a) = a := by
    rcases (M.cap_cycle_iff a).mp hc with h | h
    · rw [h, M.cap_period]
    · rw [h, M.cap_period]
  have hs : M.rotation.SameCycle d (M.flip (M.face a)) :=
    sameCycle_apply_right.mp (by simpa only [M.rotation_flip, hper] using ha)
  have hc' := hd _ hs
  rw [M.flip_involutive] at hc'
  exact hc' (sameCycle_apply_right.mpr hc)

/-- Every dart of a triangular star face is a spoke, a reversed spoke,
or a reversed link side. -/
theorem star_face_iff {d x : A} (hd : M.Interior d) :
    (∃ a, M.rotation.SameCycle d a ∧ M.face.SameCycle (M.flip a) x) ↔
      M.rotation.SameCycle d x ∨ M.rotation.SameCycle d (M.flip x) ∨
        ∃ a, M.rotation.SameCycle d a ∧ x = M.flip (M.linkSide a) := by
  constructor
  · rintro ⟨a, ha, hx⟩
    rcases (M.triangle_cycle_iff (hd a ha) _).mp hx with rfl | rfl | rfl
    · refine Or.inr (Or.inl ?_)
      rw [M.flip_involutive a]
      exact ha
    · exact Or.inl (sameCycle_apply_right.mpr ha)
    · exact Or.inr (Or.inr ⟨a, ha, (M.flip_involutive _).symm⟩)
  · rintro (hx | hx | ⟨a, ha, rfl⟩)
    · let a := M.rotation.symm x
      have he : M.rotation a = x := M.rotation.apply_symm_apply x
      have ha : M.rotation.SameCycle d a := sameCycle_apply_right.mp (he.symm ▸ hx)
      exact ⟨a, ha, he ▸ SameCycle.rfl.apply_right⟩
    · refine ⟨M.flip x, hx, ?_⟩
      rw [M.flip_involutive x]
    · refine ⟨a, ha, ?_⟩
      rw [linkSide, M.flip_involutive, M.rotation_apply]
      exact SameCycle.rfl.apply_right.apply_right

theorem linkSpokes_rotation_chain (d : A) :
    (M.linkSpokes d).IsChain fun a b => M.rotation a = b := by
  rw [List.isChain_iff_getElem]
  intro i hi
  let l := M.linkSpokes d
  have hilt : i + 1 < l.length := hi
  have hit : i < l.length := Nat.lt_of_succ_lt hilt
  change M.rotation (l[i]'hit) = l[i+1]'hilt
  have hmem : l[i] ∈ l := List.getElem_mem hit
  have hn := Equiv.Perm.next_toList_eq_apply M.rotation d l[i] hmem
  change l.next l[i] hmem = _ at hn
  rw [List.next_getElem l (M.linkSpokes_nodup d) i hit] at hn
  simpa only [Nat.mod_eq_of_lt hilt] using hn.symm

theorem linkSpokes_rotation_close (d : A) (hne : M.linkSpokes d ≠ []) :
    M.rotation ((M.linkSpokes d).getLast hne) = (M.linkSpokes d).head hne := by
  let l := M.linkSpokes d
  have hm := List.getLast_mem hne
  have hn := Equiv.Perm.next_toList_eq_apply M.rotation d (l.getLast hne) hm
  change l.next (l.getLast hne) hm = _ at hn
  rw [List.next_getLast_eq_head _ hne (M.linkSpokes_nodup d)] at hn
  exact hn.symm

def LinkShares (a b : A) : Prop := T.SharesTable (M.label a) (M.label b)

theorem linkSpokes_chain {d : A} (hd : M.Interior d) :
    (M.linkSpokes d).IsChain M.LinkShares := by
  refine (M.linkSpokes_rotation_chain d).imp_of_mem_imp ?_
  intro a b ha _ he
  rw [← he]
  exact (M.linkSide_label hd (M.linkSpokes_cycle ha)).choose

theorem linkSpokes_close {d : A} (hd : M.Interior d) (hne : M.linkSpokes d ≠ []) :
    M.LinkShares ((M.linkSpokes d).getLast hne) ((M.linkSpokes d).head hne) := by
  rw [← M.linkSpokes_rotation_close d hne]
  exact (M.linkSide_label hd (M.linkSpokes_cycle (List.getLast_mem hne))).choose

/-- Distinct spokes of a vertex without parallel edges have distinct targets. -/
theorem link_targets_distinct_of_no_parallel {d : A}
    (hnop : ∀ a b, M.rotation.SameCycle d a → M.rotation.SameCycle d b →
      M.rotation.SameCycle (M.flip a) (M.flip b) → a = b)
    {a b : A} (ha : a ∈ M.linkSpokes d) (hb : b ∈ M.linkSpokes d) (hne : a ≠ b) :
    ¬ M.rotation.SameCycle (M.flip a) (M.flip b) :=
  fun he => hne (hnop _ _ (M.linkSpokes_cycle ha) (M.linkSpokes_cycle hb) he)

theorem link_retriangulation (h : ShortCyclesHaveChords T.SharesTable) {d : A}
    (hd : M.Interior d) (h₃ : 3 ≤ (M.linkSpokes d).length)
    (h₅ : (M.linkSpokes d).length ≤ 5) :
    ∃ (a b : A) (middle : List A) (t : PolygonTriangulation M.LinkShares a middle b),
      M.linkSpokes d = a :: (middle ++ [b]) ∧ t.faces.length + 2 = (M.linkSpokes d).length := by
  let l := M.linkSpokes d
  change 3 ≤ l.length at h₃
  change l.length ≤ 5 at h₅
  have split : ∃ a b middle, l = a :: (middle ++ [b]) := by
    cases he : l with
    | nil => rw [he] at h₃; simp at h₃
    | cons a rest =>
      have hr : rest ≠ [] := by
        intro hnil
        rw [he, hnil] at h₃
        simp at h₃
      exact ⟨a, rest.getLast hr, rest.dropLast,
        (congrArg (a :: ·) (List.dropLast_append_getLast hr)).symm⟩
  obtain ⟨a, b, middle, he⟩ := split
  have len : l.length = middle.length + 2 := by
    simp only [he, List.length_cons, List.length_append, List.length_nil]
  have hne : M.linkSpokes d ≠ [] := by change l ≠ []; rw [he]; exact List.cons_ne_nil _ _
  have hba : M.LinkShares b a := by
    simpa [show M.linkSpokes d = a :: (middle ++ [b]) from he] using M.linkSpokes_close hd hne
  have hc := M.linkSpokes_chain hd
  rw [show M.linkSpokes d = a :: (middle ++ [b]) from he] at hc
  have hp : ShortCyclesHaveChords M.LinkShares :=
    h.comap_labels T.sharesTable_refl (fun {_ _} hs => hs.symm) M.label
  obtain ⟨t⟩ := PolygonTriangulation.of_short_polygon hp
    (fun u => T.sharesTable_refl (M.label u))
    (fun {_ _} hs => MultiplicationTables.SharesTable.symm T hs)
    (by omega) (by omega) hc hba
  exact ⟨a, b, middle, t, he, by rw [t.faces_length]; exact len.symm⟩

theorem replacement_face_valid (h : T.TrianglesCovered) {a b : A} {middle : List A}
    (t : PolygonTriangulation M.LinkShares a middle b) {f : A × A × A} (hf : f ∈ t.faces) :
    let s := t.face_sides hf
    T.ValidMul (T.difference s.1) (T.difference s.2.1) (T.difference s.2.2) :=
  T.difference_triangle h (t.face_sides hf).1 (t.face_sides hf).2.1 (t.face_sides hf).2.2

/-- In a two-spoke star the two link sides cannot be reversals of one
another, since the two star faces would form an entire connected
component, excluding the cap. -/
theorem linkSide_ne_flip_of_two_spokes {d a b : A} (hd : M.Interior d)
    (ha : M.rotation.SameCycle d a) (hb : M.rotation.SameCycle d b)
    (hab : M.rotation a = b) (hba : M.rotation b = a) :
    M.linkSide a ≠ M.flip (M.linkSide b) := by
  intro he
  have hr : M.linkSide b = M.flip (M.linkSide a) := by
    rw [he, M.flip_involutive]
  have hfa : M.face (M.flip a) = b := hab
  have hfb : M.face (M.flip b) = a := hba
  let P (x : A) := M.face.SameCycle (M.flip a) x ∨ M.face.SameCycle (M.flip b) x
  have pf (x : A) : P (M.face x) ↔ P x :=
    or_congr sameCycle_apply_right sameCycle_apply_right
  have pflip (x : A) (hx : P x) : P (M.flip x) := by
    rcases hx with hx | hx
    · rcases (M.triangle_cycle_iff (hd a ha) _).mp hx with rfl | rfl | rfl
      · rw [M.flip_involutive, ← hfb]
        exact Or.inr SameCycle.rfl.apply_right
      · rw [hfa]
        exact Or.inr SameCycle.rfl
      · change P (M.linkSide a)
        rw [he, linkSide, M.flip_involutive, hba, ← hfb]
        exact Or.inr SameCycle.rfl.apply_right.apply_right
    · rcases (M.triangle_cycle_iff (hd b hb) _).mp hx with rfl | rfl | rfl
      · rw [M.flip_involutive, ← hfa]
        exact Or.inl SameCycle.rfl.apply_right
      · rw [hfb]
        exact Or.inl SameCycle.rfl
      · change P (M.linkSide b)
        rw [hr, linkSide, M.flip_involutive, hab, ← hfa]
        exact Or.inl SameCycle.rfl.apply_right.apply_right
  have pg (x : A) : P (M.flip x) ↔ P x := by
    refine ⟨fun h => ?_, pflip x⟩
    have hp := pflip (M.flip x) h
    rw [M.flip_involutive x] at hp
    exact hp
  have stable {x y : A} (h : DartMap.Reaches M.flip M.face x y) : P x ↔ P y := by
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact (pg x).symm
      · exact (pf x).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rcases (stable (M.connected (M.flip a) M.cap)).mp (Or.inl SameCycle.rfl) with h | h
  · exact hd a ha h.symm
  · exact hd b hb h.symm

/-- An interior vertex of degree two forces a parallel pair with matching
oriented labels. -/
theorem parallel_equal_label_of_link_length_two {d : A}
    (hd : M.Interior d) (hlen : (M.linkSpokes d).length = 2) :
    ∃ a b, M.Parallel a b ∧ M.label a = M.label b := by
  obtain ⟨a, b, he⟩ : ∃ a b, M.linkSpokes d = [a, b] := by
    cases h : M.linkSpokes d with
    | nil => simp [h] at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [h] at hlen
      | cons b tail =>
        have htail : tail.length = 0 := by
          rw [h] at hlen
          simp only [List.length_cons] at hlen
          omega
        have hn := List.length_eq_zero_iff.mp htail
        subst tail
        exact ⟨a, b, rfl⟩
  have hne : M.linkSpokes d ≠ [] := by simp [he]
  have hab : M.rotation a = b := by
    simpa [he] using M.linkSpokes_rotation_chain d
  have hba : M.rotation b = a := by
    simpa [he] using M.linkSpokes_rotation_close d hne
  have ha := M.linkSpokes_cycle (show a ∈ M.linkSpokes d by simp [he])
  have hb := M.linkSpokes_cycle (show b ∈ M.linkSpokes d by simp [he])
  refine ⟨M.linkSide a, M.flip (M.linkSide b), ⟨?_, ?_, ?_⟩, ?_⟩
  · have hs := M.linkSide_finish b
    rw [hba] at hs
    exact (M.linkSide_start hd ha).symm.trans hs
  · have hs := M.linkSide_finish a
    rw [hab] at hs
    rw [M.flip_involutive]
    exact hs.symm.trans (M.linkSide_start hd hb)
  · exact M.linkSide_ne_flip_of_two_spokes hd ha hb hab hba
  · obtain ⟨hs, hs'⟩ := M.linkSide_label hd ha
    obtain ⟨ht, ht'⟩ := M.linkSide_label hd hb
    have hshareAB : T.SharesTable (M.label a) (M.label b) := hab ▸ hs
    have hshareBA : T.SharesTable (M.label b) (M.label a) := hba ▸ ht
    have hlabelAB : M.label (M.linkSide a) = T.difference hshareAB := by
      simpa only [hab] using hs'
    have hlabelBA : M.label (M.linkSide b) = T.difference hshareBA := by
      simpa only [hba] using ht'
    obtain ⟨i, x, y, hx, hy⟩ := hshareAB
    let hshareAB : T.SharesTable (M.label a) (M.label b) := ⟨i, x, y, hx, hy⟩
    rw [M.flip_label, hlabelAB, hlabelBA, T.difference_entry hshareAB i x y hx hy,
      T.difference_entry hshareBA i y x hy hx, T.inverseLabel_entry, mul_inv_rev, inv_inv]

end RamseyGroups.MultiplicationTables.LabelledMap
