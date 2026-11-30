module

public import Groups.Development.LabelledMapCurvature
public import Groups.Development.LabelledMapLinks
public import Groups.Development.LensCut

@[expose] public section

namespace RamseyGroups.MultiplicationTables.LabelledMap

open PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : RamseyGroups.MultiplicationTables ι G X}
variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

theorem inside_of_interior {a b : A} (ha : M.Interior a) (hab : M.rotation.SameCycle a b) :
    ¬ M.face.SameCycle M.cap b ∧ ¬ M.face.SameCycle M.cap (M.flip b) := by
  refine ⟨?_, ha b hab⟩
  intro hb
  obtain ⟨hc, hfc⟩ := (M.interior_iff a).mp ha
  rcases (M.cap_cycle_iff b).mp hb with rfl | rfl
  · exact hc hab
  · exact hfc hab

private theorem flip_next_cap_sameVertex : M.rotation.SameCycle (M.flip (M.face M.cap)) M.cap := by
  simpa only [M.cap_period] using M.corner_sameVertex (M.face M.cap)

private theorem classify_boundary {a : A}
    (h : M.face.SameCycle M.cap a ∨ M.face.SameCycle M.cap (M.flip a)) :
    (a = M.cap ∨ a = M.flip (M.face M.cap)) ∨
      (a = M.face M.cap ∨ a = M.flip M.cap) := by
  rcases h with ha | ha
  · rcases (M.cap_cycle_iff a).mp ha with he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr (Or.inl he)
  · rcases (M.cap_cycle_iff (M.flip a)).mp ha with he | he
    · have h := congrArg M.flip he
      rw [M.flip_involutive] at h
      exact Or.inr (Or.inr h)
    · have h := congrArg M.flip he
      rw [M.flip_involutive] at h
      exact Or.inl (Or.inr h)

private theorem first_cap_label_ne : M.label M.cap ≠ M.label (M.flip (M.face M.cap)) := by
  rw [M.flip_label]
  exact M.cap_different

private theorem second_cap_label_ne : M.label (M.face M.cap) ≠ M.label (M.flip M.cap) := by
  rw [M.flip_label]
  intro h
  apply M.cap_different
  simpa only [T.inverseLabel_inverseLabel] using (congrArg T.inverseLabel h).symm

private theorem first_cap_sameVertex {a : A} (ha : a = M.cap ∨ a = M.flip (M.face M.cap)) :
    M.rotation.SameCycle a M.cap := by
  rcases ha with rfl | rfl
  · exact (rfl : M.cap = M.cap).sameCycle M.rotation
  · exact M.flip_next_cap_sameVertex

private theorem second_cap_sameVertex {a : A} (ha : a = M.face M.cap ∨ a = M.flip M.cap) :
    M.rotation.SameCycle a (M.face M.cap) := by
  rcases ha with rfl | rfl
  · exact (rfl : M.face M.cap = M.face M.cap).sameCycle M.rotation
  · exact M.corner_sameVertex M.cap

private theorem eq_of_eq_label_of_two {a b c d : A}
    (ha : a = c ∨ a = d) (hb : b = c ∨ b = d)
    (hcd : M.label c ≠ M.label d) (he : M.label a = M.label b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact (hcd he).elim
  · exact (hcd he.symm).elim
  · rfl

/-- Two equally labelled parallel edges cannot both border the marked bigon. -/
theorem inside_of_equal_parallel {a b : A} (h : M.Parallel a b) (he : M.label a = M.label b) :
    (¬ M.face.SameCycle M.cap a ∧ ¬ M.face.SameCycle M.cap (M.flip a)) ∨
      (¬ M.face.SameCycle M.cap b ∧ ¬ M.face.SameCycle M.cap (M.flip b)) := by
  classical
  by_contra hn
  push Not at hn
  have ha : M.face.SameCycle M.cap a ∨ M.face.SameCycle M.cap (M.flip a) := by
    by_cases hc : M.face.SameCycle M.cap a
    · exact Or.inl hc
    · exact Or.inr (hn.1 hc)
  have hb : M.face.SameCycle M.cap b ∨ M.face.SameCycle M.cap (M.flip b) := by
    by_cases hc : M.face.SameCycle M.cap b
    · exact Or.inl hc
    · exact Or.inr (hn.2 hc)
  rcases M.classify_boundary ha with ha | ha <;> rcases M.classify_boundary hb with hb | hb
  · exact h.2.2 (M.eq_of_eq_label_of_two ha hb M.first_cap_label_ne he)
  · exact M.cap_vertices_ne (((M.first_cap_sameVertex ha).symm.trans h.1).trans
      (M.second_cap_sameVertex hb))
  · exact M.cap_vertices_ne (((M.first_cap_sameVertex hb).symm.trans h.1.symm).trans
      (M.second_cap_sameVertex ha))
  · exact h.2.2 (M.eq_of_eq_label_of_two ha hb M.second_cap_label_ne he)

/-- A two-spoke interior vertex gives an internal parallel pair. -/
theorem inside_parallel_of_link_length_two {d : A}
    (hd : M.Interior d) (hlen : (M.linkSpokes d).length = 2) :
    ∃ a b, M.Parallel a b ∧
      ¬ M.face.SameCycle M.cap a ∧ ¬ M.face.SameCycle M.cap (M.flip a) := by
  obtain ⟨a, b, hab, he⟩ := M.parallel_equal_label_of_link_length_two hd hlen
  rcases M.inside_of_equal_parallel hab he with ha | hb
  · exact ⟨a, b, hab, ha⟩
  · exact ⟨b, a, Parallel.symm M hab, hb⟩

/-- Without internal parallel edges, there is an interior star of degree three,
four or five, and distinct spokes of this star have distinct targets. -/
theorem exists_short_simple_link
    (hnop : ∀ a b, M.Parallel a b →
      ¬ (¬ M.face.SameCycle M.cap a ∧ ¬ M.face.SameCycle M.cap (M.flip a))) :
    ∃ d, M.Interior d ∧ 3 ≤ (M.linkSpokes d).length ∧ (M.linkSpokes d).length ≤ 5 ∧
      ∀ a b, M.rotation.SameCycle d a → M.rotation.SameCycle d b →
        M.rotation.SameCycle (M.flip a) (M.flip b) → a = b := by
  obtain ⟨d, hd, hlo, hhi⟩ := M.exists_short_interior_rotation
  change 2 ≤ (M.linkSpokes d).length at hlo
  change (M.linkSpokes d).length ≤ 5 at hhi
  have hne : (M.linkSpokes d).length ≠ 2 := by
    intro he
    obtain ⟨a, b, hab, hi⟩ := M.inside_parallel_of_link_length_two hd he
    exact hnop a b hab hi
  refine ⟨d, hd, by omega, hhi, ?_⟩
  intro a b ha hb ht
  by_contra he
  exact hnop a b ⟨ha.symm.trans hb, ht, he⟩ (M.inside_of_interior hd ha)

/-- Minimality in the number of faces among maps with dart types in the same universe. -/
def SizeMinimal : Prop :=
  ∀ (B : Type z) [Fintype B] [DecidableEq B] (N : LabelledMap T B),
    cycleCount M.face ≤ cycleCount N.face

theorem exists_sizeMinimal
    (h : ∃ (B : Type z) (fin : Fintype B) (dec : DecidableEq B),
      Nonempty (@LabelledMap _ _ _ _ T B fin dec)) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B), N.SizeMinimal := by
  classical
  let P (n : Nat) := ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
    cycleCount N.face = n
  have hp : ∃ n, P n := by
    obtain ⟨B, fin, dec, ⟨N⟩⟩ := h
    exact ⟨cycleCount N.face, B, fin, dec, N, rfl⟩
  obtain ⟨B, fin, dec, N, he⟩ := Nat.find_spec hp
  refine ⟨B, fin, dec, N, ?_⟩
  intro C fin' dec' N'
  rw [he]
  exact Nat.find_min' hp ⟨C, fin', dec', N', rfl⟩

/-- Replacing a short interior star by a triangulation of its simple link
reduces the number of faces of the labelled map. -/
def StarReplacement (T : RamseyGroups.MultiplicationTables ι G X) : Prop :=
  ∀ (A : Type u) [Fintype A] [DecidableEq A] (M : LabelledMap T A) (d : A),
    M.Interior d → 3 ≤ (M.linkSpokes d).length → (M.linkSpokes d).length ≤ 5 →
    (∀ a b, M.rotation.SameCycle d a → M.rotation.SameCycle d b →
      M.rotation.SameCycle (M.flip a) (M.flip b) → a = b) →
    ∀ (a b : A) (middle : List A) (t : PolygonTriangulation M.LinkShares a middle b),
      M.linkSpokes d = a :: (middle ++ [b]) →
      (∀ f (hf : f ∈ t.faces),
        let s := t.face_sides hf
        T.ValidMul (T.difference s.1) (T.difference s.2.1) (T.difference s.2.2)) →
      ∃ (B : Type u) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
        cycleCount N.face < cycleCount M.face

/-- Every generator collision reduces to the replacement of a simple interior
star of degree three, four or five by a valid link triangulation. -/
theorem generator_injective_of_star_replacement
    (hshort : ShortCyclesHaveChords T.SharesTable) (htri : T.TrianglesCovered)
    (hreplace : StarReplacement T) : Function.Injective T.generator := by
  intro top bottom he
  by_contra hn
  obtain ⟨A, fin, dec, M, hminimal⟩ := exists_sizeMinimal (exists_labelledMap_of_collision hn he)
  have hnop : ∀ a b, M.Parallel a b →
      ¬ (¬ M.face.SameCycle M.cap a ∧ ¬ M.face.SameCycle M.cap (M.flip a)) := by
    intro a b hab hi
    obtain ⟨B, _, _, N, hless⟩ := M.smaller_of_interior_parallel hab hi
    exact (Nat.not_lt_of_ge (hminimal B N)) hless
  obtain ⟨d, hi, h₃, h₅, hsimple⟩ := M.exists_short_simple_link hnop
  obtain ⟨a, b, middle, t, hl, -⟩ := M.link_retriangulation hshort hi h₃ h₅
  obtain ⟨B, _, _, N, hless⟩ := hreplace A M d hi h₃ h₅ hsimple a b middle t hl
    fun _ hf => M.replacement_face_valid htri t hf
  exact (Nat.not_lt_of_ge (hminimal B N)) hless

end RamseyGroups.MultiplicationTables.LabelledMap
