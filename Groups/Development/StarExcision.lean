module

public import Groups.Development.LinkBoundary
public import Groups.Development.EdgeDeletionFaces
public import Groups.Development.DeleteEdgeConnected

@[expose] public section

/-! Deleting the spokes of an interior star merges its triangles into one face. -/

namespace RamseyGroups.MultiplicationTables.LabelledMap

open Equiv.Perm DartMap PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}
variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

/-- The dart on the link side oriented with the star face on its inside. -/
def inwardSide (a : A) : A := M.flip (M.linkSide a)

/-- All the surviving darts and the unchanged face and rotation steps during
excision. A deleted spoke changes one inward side's face successor. -/
structure PartialStarExcision (d : A) (removed : Finset A) (B : Type z)
    [Fintype B] [DecidableEq B] where
  embed : B ↪ A
  removed_spokes : ∀ a ∈ removed, M.rotation.SameCycle d a
  flip : Equiv.Perm B
  face : Equiv.Perm B
  flip_involutive : Function.Involutive flip
  flip_ne : ∀ x, flip x ≠ x
  connected : ∀ x y, Reaches flip face x y
  spherical : cycleCount face + cycleCount flip + cycleCount (face * flip) = Fintype.card B + 2
  loopless : ∀ x, ¬ (face * flip).SameCycle x (flip x)
  survives : ∀ a, (∃ x, embed x = a) ↔ a ∉ removed ∧ M.flip a ∉ removed
  flip_old : ∀ x, embed (flip x) = M.flip (embed x)
  rotation_sameCycle : ∀ x y, (face * flip).SameCycle x y ↔ M.rotation.SameCycle (embed x) (embed y)
  rotation_next : ∀ x, (∃ y, embed y = M.rotation (embed x)) →
    embed ((face * flip) x) = M.rotation (embed x)
  face_old : ∀ x, (∀ a, M.rotation.SameCycle d a → ¬ M.face.SameCycle (M.flip a) (embed x)) →
    embed (face x) = M.face (embed x)
  face_boundary : ∀ a, M.rotation.SameCycle d a → ∀ x, embed x = M.inwardSide a →
    embed (face x) = if a ∈ removed then M.inwardSide (M.rotation.symm a) else M.flip a

namespace PartialStarExcision

variable {M} {d : A} {removed : Finset A} {B : Type z} [Fintype B] [DecidableEq B]
variable (S : M.PartialStarExcision d removed B)

/-- Initially all darts are retained. -/
def initial (hd : M.Interior d) : M.PartialStarExcision d ∅ A where
  embed := Function.Embedding.refl A
  removed_spokes := by simp
  flip := M.flip
  face := M.face
  flip_involutive := M.flip_involutive
  flip_ne := M.flip_ne
  connected := M.connected
  spherical := M.spherical
  loopless := M.loopless
  survives := by simp
  flip_old _ := rfl
  rotation_sameCycle _ _ := Iff.rfl
  rotation_next _ _ := rfl
  face_old _ _ := rfl
  face_boundary a ha x hx := by
    change x = M.inwardSide a at hx
    subst x
    simpa only [Finset.notMem_empty, ite_false, Function.Embedding.refl_apply, inwardSide] using
      M.face_link_boundary hd ha

theorem rotation_ne_flip (x : B) : (S.face * S.flip) x ≠ S.flip x := by
  intro h
  exact S.loopless x (h ▸ SameCycle.rfl.apply_right)

theorem reverse_rotation_ne (x : B) : (S.face * S.flip) (S.flip x) ≠ x := by
  intro h
  have hp : (S.face * S.flip).SameCycle (S.flip x) ((S.face * S.flip) (S.flip x)) :=
    SameCycle.rfl.apply_right
  exact S.loopless x ((h ▸ hp).symm)

theorem inward_survives (hd : M.Interior d) {a : A}
    (ha : M.rotation.SameCycle d a) : ∃ x, S.embed x = M.inwardSide a := by
  apply (S.survives _).2
  have h := M.linkSide_off_star hd ha
  exact ⟨(fun hmem => h.2 (S.removed_spokes _ hmem)), by
    rw [inwardSide, M.flip_involutive]
    exact fun hmem => h.1 (S.removed_spokes _ hmem)⟩

theorem face_spoke (hd : M.Interior d) (x : B) (hx : M.rotation.SameCycle d (S.embed x)) :
    S.embed (S.face x) = M.inwardSide (M.rotation.symm (S.embed x)) := by
  have hp : M.rotation.SameCycle d (M.rotation.symm (S.embed x)) :=
    sameCycle_apply_right.mp (by simpa only [M.rotation.apply_symm_apply] using hx)
  have hs : ∃ y, S.embed y = M.rotation (S.embed (S.flip x)) := by
    rw [S.flip_old, M.rotation_flip, M.face_spoke_eq_previous_link_boundary]
    exact inward_survives S hd hp
  have h := S.rotation_next (S.flip x) hs
  rw [mul_apply, S.flip_involutive x, S.flip_old, M.rotation_flip,
    M.face_spoke_eq_previous_link_boundary] at h
  exact h

theorem reverse_rotation_not_fixed (hd : M.Interior d) (x : B)
    (hx : M.rotation.SameCycle d (S.embed x)) : (S.face * S.flip) (S.flip x) ≠ S.flip x := by
  intro he
  have hin : M.rotation.SameCycle d (M.rotation.symm (S.embed x)) :=
    sameCycle_apply_right.mp (by simpa only [M.rotation.apply_symm_apply] using hx)
  have heq : M.inwardSide (M.rotation.symm (S.embed x)) = M.flip (S.embed x) := by
    simpa only [mul_apply, S.flip_involutive x, S.flip_old, face_spoke S hd x hx] using
      congrArg S.embed he
  have heq' : M.flip (M.inwardSide (M.rotation.symm (S.embed x))) = S.embed x := by
    rw [heq, M.flip_involutive]
  have hoff := (M.linkSide_off_star hd hin).1
  rw [← M.flip_involutive (M.linkSide (M.rotation.symm (S.embed x)))] at hoff
  exact hoff (heq'.symm ▸ hx)

/-- Removing one surviving spoke either merges different faces or removes
the last edge at the centre. -/
def erase (hd : M.Interior d) (a : B) (ha : M.rotation.SameCycle d (S.embed a))
    (hcase : ((S.face * S.flip) a ≠ a ∧ ¬ S.face.SameCycle a (S.flip a)) ∨
      (S.face * S.flip) a = a) :
    M.PartialStarExcision d (insert (S.embed a) removed) (EdgeComplement a (S.flip a)) := by
  let b := S.flip a
  have hb : S.flip b = a := S.flip_involutive a
  have hab : a ≠ b := (S.flip_ne a).symm
  have hra : (S.face * S.flip) a ≠ b := rotation_ne_flip S a
  have hrb : (S.face * S.flip) b ≠ a := reverse_rotation_ne S a
  let flip' := deleteFlip S.flip (rfl : S.flip a = b) hb
  let face' := deleteFace S.face S.flip hab rfl hb hra
  let embed' : EdgeComplement a b ↪ A := (Function.Embedding.subtype _).trans S.embed
  have same_face (x : EdgeComplement a b) : (face' x).val =
      if S.face x.val = a then S.face b else if S.face x.val = b then S.face a else S.face x.val := by
    simpa only [mul_apply, show S.flip a = b from rfl, hb] using
      deleteFace_apply S.face S.flip hab (rfl : S.flip a = b) hb hra hrb S.flip_involutive x
  have hface (x : EdgeComplement a b) :
      embed' (face' x) =
        if S.face x.val = a then S.embed (S.face b)
        else if S.face x.val = b then S.embed (S.face a) else S.embed (S.face x.val) := by
    change S.embed (face' x).val = _
    rw [same_face]
    split
    · rfl
    · split <;> rfl
  have hemb (x : EdgeComplement a b) : embed' x = S.embed x.val := rfl
  refine {
    embed := embed'
    removed_spokes := ?_
    flip := flip'
    face := face'
    flip_involutive := deleteFlip_involutive S.flip rfl hb S.flip_involutive
    flip_ne := deleteFlip_has_no_fixed S.flip rfl hb S.flip_ne
    connected := ?_
    spherical := ?_
    loopless := delete_loopless S.face S.flip hab rfl hb hra S.flip_involutive S.loopless
    survives := ?_
    flip_old := ?_
    rotation_sameCycle := ?_
    rotation_next := ?_
    face_old := ?_
    face_boundary := ?_ }
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact S.removed_spokes _ hx
  · intro x y
    rcases hcase with ⟨hmove, hfaces⟩ | hleaf
    · exact delete_connected_of_distinct S.face S.flip hab rfl hb hra hrb S.flip_involutive
        hfaces hmove (reverse_rotation_not_fixed S hd a ha) S.connected x y
    · exact delete_connected_of_leaf S.face S.flip hab rfl hb hra hrb S.flip_involutive
        hleaf (reverse_rotation_not_fixed S hd a ha) S.connected x y
  · have hs := delete_spherical S.face S.flip hab rfl hb hra S.flip_involutive
      (reverse_rotation_not_fixed S hd a ha) hcase
      (by rw [Nat.add_comm (cycleCount S.flip)]; exact S.spherical)
    rw [Nat.add_comm (cycleCount face')]
    exact hs
  · intro x
    simp only [Finset.mem_insert, not_or]
    have hx : (¬ M.flip x = S.embed a) ↔ ¬ x = S.embed b := by
      change M.flip x ≠ S.embed a ↔ x ≠ S.embed (S.flip a)
      rw [S.flip_old, ← M.flip_involutive (S.embed a), M.flip.injective.ne_iff,
        M.flip_involutive (S.embed a)]
    change (∃ x₁, embed' x₁ = x) ↔
      (¬ x = S.embed a ∧ x ∉ removed) ∧ (¬ M.flip x = S.embed a) ∧ M.flip x ∉ removed
    rw [hx]
    constructor
    · rintro ⟨y, rfl⟩
      rw [hemb]
      obtain ⟨hx, hy⟩ := (S.survives (S.embed y.val)).1 ⟨_, rfl⟩
      exact ⟨⟨S.embed.injective.ne y.2.1, hx⟩, S.embed.injective.ne y.2.2, hy⟩
    · rintro ⟨⟨hna, hn₁⟩, hnb, hn₂⟩
      obtain ⟨y, rfl⟩ := (S.survives x).2 ⟨hn₁, hn₂⟩
      exact ⟨⟨y, fun h => hna (congrArg S.embed h), fun h => hnb (congrArg S.embed h)⟩, rfl⟩
  · intro x
    rw [hemb, hemb, deleteFlip_apply, S.flip_old]
  · intro x y
    rw [hemb, hemb, deleteFace_mul_deleteFlip S.face S.flip hab rfl hb hra S.flip_involutive,
      deleteRotation, sameCycle_skipPair_iff, S.rotation_sameCycle]
  · rintro x ⟨y, hy⟩
    rw [hemb] at hy
    have horig := S.rotation_next x.val ⟨y.val, hy⟩
    have hxy : (S.face * S.flip) x.val = y.val := S.embed.injective (horig.trans hy.symm)
    rw [hemb, hemb, deleteFace_mul_deleteFlip S.face S.flip hab rfl hb hra S.flip_involutive,
      deleteRotation, skipPair_apply _ hab hra hrb, hxy, ite_eq_right y.2.1, ite_eq_right y.2.2, hy]
    rfl
  · intro x hx
    have hx' : ∀ c, M.rotation.SameCycle d c → ¬ M.face.SameCycle (M.flip c) (S.embed x.val) := hx
    have h₁ : S.face x.val ≠ a := by
      intro he
      have h := (S.face_old x.val hx').symm
      rw [he] at h
      apply hx' (M.rotation.symm (S.embed a))
      · exact sameCycle_apply_right.mp (by simpa only [M.rotation.apply_symm_apply] using ha)
      · have ht : M.face.SameCycle (M.flip (M.rotation.symm (S.embed a))) (S.embed a) := by
          have hnext := M.rotation.apply_symm_apply (S.embed a)
          exact (show M.face.SameCycle (M.flip (M.rotation.symm (S.embed a)))
            (M.rotation (M.rotation.symm (S.embed a))) from SameCycle.rfl.apply_right).trans
              (hnext.sameCycle M.face)
        exact sameCycle_apply_right.mp (h.symm ▸ ht)
    have h₂ : S.face x.val ≠ b := by
      intro he
      have h := S.face_old x.val hx'
      rw [he, show b = S.flip a from rfl, S.flip_old] at h
      exact hx' (S.embed a) ha (sameCycle_apply_right.mp (h ▸ SameCycle.rfl))
    rw [hface, ite_eq_right h₁, ite_eq_right h₂, S.face_old x.val hx']
    rfl
  · intro c hc x hx
    have hold := S.face_boundary c hc x.val hx
    have ha' : S.embed a ∉ removed := ((S.survives _).1 ⟨a, rfl⟩).1
    have hrev : S.embed b = M.flip (S.embed a) := S.flip_old a
    have hnot : M.flip c ≠ S.embed a := by
      intro he
      exact M.loopless c (hc.symm.trans (he.symm ▸ ha))
    rw [hface]
    by_cases hmem : c ∈ removed
    · have hskip : ¬ M.rotation.SameCycle d (M.inwardSide (M.rotation.symm c)) ∧
          ¬ M.rotation.SameCycle d (M.flip (M.inwardSide (M.rotation.symm c))) := by
        have hp : M.rotation.SameCycle d (M.rotation.symm c) :=
          sameCycle_apply_right.mp (by simpa only [M.rotation.apply_symm_apply] using hc)
        have h := M.linkSide_off_star hd hp
        rw [inwardSide, M.flip_involutive]
        exact h.symm
      rw [ite_eq_left hmem] at hold
      have h₁ : S.face x.val ≠ a := by
        intro he
        exact hskip.1 ((hold.symm.trans (congrArg S.embed he)) ▸ ha)
      have h₂ : S.face x.val ≠ b := by
        intro he
        have eq := congrArg M.flip (hold.symm.trans ((congrArg S.embed he).trans hrev))
        rw [M.flip_involutive] at eq
        exact hskip.2 (eq ▸ ha)
      rw [ite_eq_right h₁, ite_eq_right h₂, hold, ite_eq_left (Finset.mem_insert_of_mem hmem)]
    · rw [ite_eq_right hmem] at hold
      have h₁ : S.face x.val ≠ a := fun he => hnot (hold.symm.trans (congrArg S.embed he))
      by_cases hca : c = S.embed a
      · have h₂ : S.face x.val = b := S.embed.injective (hold.trans (hca.symm ▸ hrev.symm))
        rw [ite_eq_right h₁, ite_eq_left h₂, face_spoke S hd a ha, hca, ite_eq_left (Finset.mem_insert_self _ _)]
      · have h₂ : S.face x.val ≠ b := fun he => hca
          (M.flip.injective (hold.symm.trans ((congrArg S.embed he).trans hrev)))
        have hn : c ∉ insert (S.embed a) removed := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hca, hmem⟩
        rw [ite_eq_right h₁, ite_eq_right h₂, hold, ite_eq_right hn]

/-- The next spoke and its reverse are still in their original triangular
face when no earlier deletion removed the next spoke. -/
theorem merge_case (hd : M.Interior d) (a c : B)
    (ha : M.rotation.SameCycle d (S.embed a)) (hc : S.embed c = M.rotation (S.embed a)) :
    (S.face * S.flip) a ≠ a ∧ ¬ S.face.SameCycle a (S.flip a) := by
  have hca : S.face (S.flip a) = c :=
    S.embed.injective ((S.rotation_next a ⟨c, hc⟩).trans hc.symm)
  have hinterior : M.Interior (S.embed a) := fun x hx => hd x (ha.trans hx)
  have hac : c ≠ a := by
    intro h
    exact M.rotation_ne_at_interior hinterior (hc.symm.trans (congrArg S.embed h))
  refine ⟨fun h => hac (hca.symm.trans h), ?_⟩
  obtain ⟨q, hq⟩ := S.inward_survives hd ha
  have hmem : S.embed a ∉ removed := ((S.survives _).1 ⟨a, rfl⟩).1
  have hqrev : S.face q = S.flip a := by
    apply S.embed.injective
    rw [S.face_boundary _ ha q hq, ite_eq_right hmem, S.flip_old]
  have hcy : M.rotation.SameCycle d (S.embed c) := hc.symm ▸ sameCycle_apply_right.mpr ha
  have hcq : S.face c = q := by
    apply S.embed.injective
    rw [S.face_spoke hd c hcy, hc, M.rotation.symm_apply_apply, hq]
  have hqa : q ≠ a := by
    intro h
    apply (M.linkSide_off_star hd ha).2
    change M.rotation.SameCycle d (M.inwardSide (S.embed a))
    rw [← hq, h]
    exact ha
  intro h
  have htri : ∀ n : ℕ,
      (S.face ^ n) (S.flip a) = S.flip a ∨ (S.face ^ n) (S.flip a) = c ∨
        (S.face ^ n) (S.flip a) = q := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', mul_apply]
      rcases ih with he | he | he
      · exact Or.inr (Or.inl ((congrArg S.face he).trans hca))
      · exact Or.inr (Or.inr ((congrArg S.face he).trans hcq))
      · exact Or.inl ((congrArg S.face he).trans hqrev)
  obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
  rcases htri n with he | he | he
  · exact S.flip_ne a (he.symm.trans hn)
  · exact hac (he.symm.trans hn)
  · exact hqa (he.symm.trans hn)

/-- A spoke is a leaf when it is the only surviving dart at the centre. -/
theorem leaf_case (a : B) (ha : M.rotation.SameCycle d (S.embed a))
    (only : ∀ x, M.rotation.SameCycle d (S.embed x) → x = a) :
    (S.face * S.flip) a = a :=
  only _ (ha.trans ((S.rotation_sameCycle a _).1 SameCycle.rfl.apply_right))

theorem erase_merge_count (hd : M.Interior d) (a : B) (ha : M.rotation.SameCycle d (S.embed a))
    (hmove : (S.face * S.flip) a ≠ a) (hfaces : ¬ S.face.SameCycle a (S.flip a)) :
    cycleCount (S.erase hd a ha (Or.inl ⟨hmove, hfaces⟩)).face + 1 = cycleCount S.face := by
  exact cycleCount_deleteFace_of_distinct S.face S.flip (S.flip_ne a).symm rfl
    (S.flip_involutive a) (S.rotation_ne_flip a) S.flip_involutive hfaces hmove
    (S.reverse_rotation_not_fixed hd a ha)

theorem erase_leaf_count (hd : M.Interior d) (a : B) (ha : M.rotation.SameCycle d (S.embed a))
    (hleaf : (S.face * S.flip) a = a) :
    cycleCount (S.erase hd a ha (Or.inr hleaf)).face = cycleCount S.face := by
  exact cycleCount_deleteFace_of_leaf S.face S.flip (S.flip_ne a).symm rfl
    (S.flip_involutive a) (S.rotation_ne_flip a) S.flip_involutive hleaf
    (S.reverse_rotation_not_fixed hd a ha)

/-- A spoke not yet deleted has a unique representative in the surviving darts. -/
theorem spoke_survives {a : A} (ha : M.rotation.SameCycle d a) (hn : a ∉ removed) :
    ∃ x, S.embed x = a := by
  refine (S.survives _).2 ⟨hn, ?_⟩
  exact fun h => M.loopless a (ha.symm.trans (S.removed_spokes _ h))

end PartialStarExcision

end RamseyGroups.MultiplicationTables.LabelledMap
