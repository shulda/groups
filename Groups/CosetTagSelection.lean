module

public import Groups.CosetOverlaps
public import Groups.PartitionSelection
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace RamseyGroups

open scoped BigOperators

universe u v w z

section MarkTags

variable {I : Type u} {X : Type v} {G : Type w} [Group G]
variable (carriers : I → Set X) (groupOn : Set I → Subgroup G)

/-- Lift a marked carrier at a position of the coset picture. -/
def liftedMark (i : I) (g : G) : Set (CosetPoint (fun x => groupOn {j | x ∈ carriers j})) :=
  (fun x => CosetPoint.ofPosition (H := fun y => groupOn {j | y ∈ carriers j}) x g) '' carriers i

/-- All representatives of the same left coset of the mark subgroup lift a
marked carrier to the same set. -/
theorem liftedMark_eq_of_leftRel (hmono : Monotone groupOn) (i : I) {g h : G}
    (hrel : QuotientGroup.leftRel (groupOn {i}) g h) :
    liftedMark carriers groupOn i g = liftedMark carriers groupOn i h := by
  have hh : g⁻¹ * h ∈ groupOn {i} := QuotientGroup.leftRel_apply.mp hrel
  have he (x : X) (hx : x ∈ carriers i) :
      CosetPoint.ofPosition (H := fun y => groupOn {j | y ∈ carriers j}) x g =
        CosetPoint.ofPosition x h := by
    refine CosetPoint.ofPosition_eq_iff.2 ⟨rfl, hmono ?_ hh⟩
    rintro j (rfl : j = i)
    exact hx
  ext p
  constructor
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, (he x hx).symm.trans hp⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, (he x hx).trans hp⟩

/-- Realise a marked coset tag as the corresponding lifted carrier. -/
def markOfTag (hmono : Monotone groupOn) (i : I) :
    (G ⧸ groupOn {i}) → Set (CosetPoint (fun x => groupOn {j | x ∈ carriers j})) :=
  Quotient.lift (liftedMark carriers groupOn i) (fun _ _ h => liftedMark_eq_of_leftRel _ _ hmono i h)

@[simp]
theorem markOfTag_mk (hmono : Monotone groupOn) (i : I) (g : G) :
    markOfTag carriers groupOn hmono i (QuotientGroup.mk g) = liftedMark carriers groupOn i g := rfl

/-- Shared marks only need tags for indices outside the private set. -/
abbrev SharedMarkTag (privates : Set I) :=
  Σ i : {i : I // i ∉ privates}, G ⧸ groupOn {i.val}

/-- Every shared mark has at most `#G / L` tags when its subgroup has
at least `L` elements. -/
theorem sharedMarkTag_card_bound [Fintype I] [Fintype G] (privates : Set I) {L : Nat}
    (hL : 0 < L)
    (hlarge : ∀ i ∉ privates, L ≤ Nat.card (groupOn {i})) :
    Nat.card (SharedMarkTag groupOn privates) ≤ Fintype.card I * (Fintype.card G / L) := by
  classical
  let P := {i : I // i ∉ privates}
  let (i : P) : Fintype (G ⧸ groupOn {i.val}) := Fintype.ofFinite _
  have bound (i : P) : Fintype.card (G ⧸ groupOn {i.val}) ≤ Fintype.card G / L := by
    let H := groupOn {i.val}
    have hi : Fintype.card (G ⧸ H) = H.index := (Nat.card_eq_fintype_card (α := G ⧸ H)).symm
    rw [hi, Nat.le_div_iff_mul_le hL, ← Nat.card_eq_fintype_card, ← H.index_mul_card]
    exact Nat.mul_le_mul_left _ (hlarge i.val i.property)
  unfold SharedMarkTag
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    ∑ i : P, Fintype.card (G ⧸ groupOn {i.val}) ≤ ∑ _ : P, Fintype.card G / L :=
      Finset.sum_le_sum (fun i _ => bound i)
    _ = Fintype.card P * (Fintype.card G / L) := by simp
    _ ≤ Fintype.card I * (Fintype.card G / L) :=
      Nat.mul_le_mul_right _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

end MarkTags

/-- The partition selection lemma on a full coset picture. Each source mark
has a carrier. The selected class at each group position depends only on the
given picture, partitions and colour count. -/
theorem exists_coset_partition_selection
    {I : Type u} {X : Type v} {G : Type w} {J C : Type z}
    [Fintype I] [Group G] [Fintype G] [Fintype C] [Nonempty C] {r p L : Nat}
    (hr : 0 < r) (hrp : r ≤ 2 ^ p)
    (hL : 0 < L) (hlargeL : Fintype.card C * Fintype.card I * p < L)
    (carriers : I → Set X) (marks : J → Set I) (classOf : J → C) (privates : Set I)
    (groupOn : Set I → Subgroup G) (hmono : Monotone groupOn)
    (hlarge : ∀ i ∉ privates, L ≤ Nat.card (groupOn {i}))
    (hprivate : ∀ ⦃j k i⦄, i ∈ privates → i ∈ marks j → i ∈ marks k → classOf j = classOf k)
    (hramsey : ∀ colour : I → Fin r, ∃ j, MarksMonochromatic marks colour j) :
    ∃ assign : G → C, ∀ colour : Set (CosetPoint (fun x => groupOn {i | x ∈ carriers i})) → Fin r,
      ∃ (g : G) (j : J), classOf j = assign g ∧
        ∀ ⦃i i'⦄, i ∈ marks j → i' ∈ marks j →
          colour (liftedMark carriers groupOn i g) = colour (liftedMark carriers groupOn i' g) := by
  classical
  let WTag := SharedMarkTag groupOn privates
  let : Fintype WTag := Fintype.ofFinite _
  let W := WTag → Fin r
  let n := Fintype.card WTag
  let m := p * n
  let sharedAt (g : G) (w : W) (i : I) : Fin r :=
    if h : i ∉ privates then w ⟨⟨i, h⟩, QuotientGroup.mk g⟩ else ⟨0, hr⟩
  have hW : Fintype.card W ≤ 2 ^ m := by
    change Fintype.card (WTag → Fin r) ≤ 2 ^ (p * n)
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hrp _
  have hTag : n ≤ Fintype.card I * (Fintype.card G / L) := by
    simpa only [Nat.card_eq_fintype_card] using sharedMarkTag_card_bound groupOn privates hL hlarge
  have hP : Fintype.card C * m < Fintype.card G := by
    let t := Fintype.card G / L
    have hg : 0 < Fintype.card G := Fintype.card_pos
    by_cases ht : t = 0
    · have hzero : n = 0 := by
        apply Nat.eq_zero_of_le_zero
        simpa [t, ht] using hTag
      simpa [m, hzero] using hg
    · have htpos : 0 < t := Nat.pos_of_ne_zero ht
      calc
        Fintype.card C * m ≤ (Fintype.card C * Fintype.card I * p) * t := by
          unfold m
          have hm := Nat.mul_le_mul_left (Fintype.card C * p) hTag
          simpa only [t, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm
        _ < L * t := Nat.mul_lt_mul_of_pos_right hlargeL htpos
        _ ≤ Fintype.card G := by simpa [t, Nat.mul_comm] using Nat.div_mul_le_self (Fintype.card G) L
  obtain ⟨assign, has⟩ := exists_partition_selection marks classOf privates hprivate hramsey sharedAt hW hP
  refine ⟨assign, fun colour => ?_⟩
  let w : W := fun tag => colour (markOfTag carriers groupOn hmono tag.1.val tag.2)
  let localColour (g : G) (i : I) : Fin r := colour (liftedMark carriers groupOn i g)
  obtain ⟨g, j, hclass, hmonoJ⟩ := has w localColour
  have he (i : I) : privateColour privates (sharedAt g w) (localColour g) i =
      colour (liftedMark carriers groupOn i g) := by
    by_cases hi : i ∈ privates
    · unfold privateColour
      rw [ite_eq_left hi]
    · unfold privateColour sharedAt
      rw [ite_eq_right hi, dite_eq_left hi]
      rfl
  refine ⟨g, j, hclass, ?_⟩
  intro i i' hi hi'
  exact (he i).symm.trans ((hmonoJ hi hi').trans (he i'))

end RamseyGroups
