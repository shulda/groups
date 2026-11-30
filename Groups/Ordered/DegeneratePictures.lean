module

public import Groups.Ordered.SparsePicture
public import Mathlib.SetTheory.Cardinal.NatCard

public section

namespace RamseyGroups

variable {A B : Type} [Group A] [LinearOrder A] [Group B] [LinearOrder B]

/-- With at most one marked source embedding, the target table is a sparse picture. -/
theorem exists_single_table_picture [Finite B] [Subsingleton (OrderedGroupEmbedding A B)]
    (r : ℕ) : Nonempty (FiniteSparsePicture A B r) := by
  let chart : Unit → B ↪ B := fun _ => Function.Embedding.refl B
  have shares (a b : B) : SharesChart chart a b := ⟨(), a, b, rfl, rfl⟩
  exact ⟨{
    Points := B
    Index := Unit
    chart := chart
    increasing := fun _ => strictMono_id
    ramsey := fun colour => ⟨(), fun a b => by rw [Subsingleton.elim a b]⟩
    overlap := fun _ _ => AllowedOverlap.identity
    triangles := fun {_ _ _} _ _ _ => ⟨(), _, _, _, rfl, rfl, rfl⟩
    shortCycles := {
      square := fun a _ c _ _ _ _ _ _ => Or.inl (shares a c)
      pentagon := fun a _ c _ _ _ _ _ _ _ _ => Or.inl (shares a c) } }⟩

/-- The sparse picture theorem only needs the case of a nontrivial source
that embeds as a proper subgroup of the target. -/
theorem hasFiniteSparsePictures_of_proper_source
    (proper : ∀ (A B : Type) [Group A] [LinearOrder A] [Finite A]
      [Group B] [LinearOrder B] [Finite B] (r : ℕ), 0 < r →
      Nonempty (OrderedGroupEmbedding A B) → 1 < Nat.card A →
      Nat.card A < Nat.card B → Nonempty (FiniteSparsePicture A B r)) :
    HasFiniteSparsePictures := by
  classical
  intro A B _ _ _ _ _ _ r hr
  by_cases hs : Subsingleton (OrderedGroupEmbedding A B)
  · exact exists_single_table_picture r
  let : Nontrivial (OrderedGroupEmbedding A B) := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨a, b, hab⟩ := exists_pair_ne (OrderedGroupEmbedding A B)
  have cardA : 1 < Nat.card A := by
    by_contra h
    let : Subsingleton A := (Finite.card_le_one_iff_subsingleton (α := A)).mp (Nat.le_of_not_gt h)
    apply hab
    ext x
    rw [Subsingleton.elim x (1 : A), a.map_one, b.map_one]
  have properCard : Nat.card A < Nat.card B := by
    by_contra h
    have sameCard : Nat.card A = Nat.card B :=
      (Nat.card_le_card_of_injective a a.injective).antisymm (Nat.le_of_not_gt h)
    have onto (e : OrderedGroupEmbedding A B) : Function.Surjective e :=
      ((Nat.bijective_iff_injective_and_card e).mpr ⟨e.injective, sameCard⟩).surjective
    apply hab
    exact OrderedGroupEmbedding.eq_of_range_eq
      ((Set.range_eq_univ.mpr (onto a)).trans (Set.range_eq_univ.mpr (onto b)).symm)
  exact proper A B r hr ⟨a⟩ cardA properCard

end RamseyGroups
