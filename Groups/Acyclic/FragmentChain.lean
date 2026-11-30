module

public import Groups.Acyclic.Fragments
public import Groups.Acyclic.FragmentPaths

public section

/-!
# Fragment paths in a restricted Cayley chain

The pieces of a block in the restricted alphabet are left cosets of the
intersection subgroup. The seam matching gives a chain of pieces through
any point. The chain is closed under the original seam identifications.
-/

namespace RamseyGroups

open scoped Pointwise

universe u v

section

variable {I : Type u} {G : Type v} [Group G] {K : Set I → Subgroup G}
variable {n : ℕ} (D : Fin n → Set I) (anchor : Fin n → G) (M : Set I)

@[ext]
structure CosetFragment (K : Set I → Subgroup G) (D : Fin n → Set I) (anchor : Fin n → G)
    (M : Set I) where
  tag : Fin n
  carrier : Set G
  isCoset : ∃ a : G, a ∈ anchor tag • (K (D tag) : Set G) ∧ carrier = a • (K (D tag ∩ M) : Set G)

namespace CosetFragment

variable (hinter : ∀ D E, K D ⊓ K E = K (D ∩ E))

/-- The smaller coset containing a given point of a block. -/
@[expose] def ofPoint (i : Fin n) (x : G) (hx : x ∈ anchor i • (K (D i) : Set G)) :
    CosetFragment K D anchor M :=
  ⟨i, x • (K (D i ∩ M) : Set G), ⟨x, hx, rfl⟩⟩

theorem mem_ofPoint (i : Fin n) (x : G) (hx : x ∈ anchor i • (K (D i) : Set G)) :
    x ∈ (ofPoint D anchor M i x hx).carrier :=
  mem_own_leftCoset (K (D i ∩ M)).toSubmonoid x

include hinter in
theorem carrier_subset (F : CosetFragment K D anchor M) :
    F.carrier ⊆ anchor F.tag • (K (D F.tag) : Set G) := by
  obtain ⟨a, ha, hF⟩ := F.isCoset
  have he := (leftCoset_eq_iff (K (D F.tag))).2 ((mem_leftCoset_iff _).1 ha)
  rw [hF, he]
  intro x hx
  exact (mem_leftCoset_iff _).2 (subgroupOn_monotone hinter Set.inter_subset_left
    ((mem_leftCoset_iff _).1 hx))

/-- Two consecutive fragments are linked if they share a point. -/
@[expose] def Adjacent (F H : CosetFragment K D anchor M) : Prop :=
  H.tag.val = F.tag.val + 1 ∧ (F.carrier ∩ H.carrier).Nonempty

private theorem eq_of_tag_eq_of_common {F H : CosetFragment K D anchor M}
    (htag : F.tag = H.tag) {x : G} (hF : x ∈ F.carrier) (hH : x ∈ H.carrier) : F = H := by
  obtain ⟨i, C, ⟨a, ha, hca⟩⟩ := F
  obtain ⟨j, C', ⟨b, hb, hcb⟩⟩ := H
  dsimp at htag hF hH
  subst j
  subst C
  subst C'
  have ha' := (leftCoset_eq_iff (K (D i ∩ M))).2 ((mem_leftCoset_iff _).1 hF)
  have hb' := (leftCoset_eq_iff (K (D i ∩ M))).2 ((mem_leftCoset_iff _).1 hH)
  exact CosetFragment.ext rfl (ha'.trans hb'.symm)

include hinter in
private theorem eq_of_neighbours_of_tag_eq {F H H' : CosetFragment K D anchor M}
    (htag : H.tag = H'.tag) (hne : (F.carrier ∩ H.carrier).Nonempty)
    (hne' : (F.carrier ∩ H'.carrier).Nonempty) : H = H' := by
  obtain ⟨x, hx, hxH⟩ := hne
  obtain ⟨y, hy, hyH'⟩ := hne'
  obtain ⟨a, _, ha⟩ := F.isCoset
  obtain ⟨b, _, hb⟩ := H.isCoset
  have hx' : x ∈ a • (K (D F.tag ∩ M) : Set G) ∩ anchor H.tag • (K (D H.tag) : Set G) :=
    ⟨ha ▸ hx, carrier_subset D anchor M hinter H hxH⟩
  have hy' : y ∈ a • (K (D F.tag ∩ M) : Set G) ∩ anchor H.tag • (K (D H.tag) : Set G) :=
    ⟨ha ▸ hy, by rw [htag]; exact carrier_subset D anchor M hinter H' hyH'⟩
  have hyH : y ∈ H.carrier := by
    rw [hb]
    exact fragment_seam_meets_unique hinter hx' hy' (hb ▸ hxH)
  exact eq_of_tag_eq_of_common D anchor M htag hyH hyH'

include hinter in
/-- Through each fragment there is a path of at most the original number of
blocks, with a unique fragment at each occupied tier. Every seam meeting
that path connects to another fragment of the path. -/
theorem exists_fragment_chain (F : CosetFragment K D anchor M) :
    ∃ L : List (CosetFragment K D anchor M), F ∈ L ∧ L.IsChain (Adjacent D anchor M) ∧
      ∀ a ∈ L, ∀ b, Adjacent D anchor M a b ∨ Adjacent D anchor M b a → b ∈ L := by
  apply exists_fragmentPath (tier := fun F => F.tag.val) (bound := n)
  · exact fun _ _ h => h.1
  · exact fun x => x.tag.isLt
  · intro x y z hy hz
    exact eq_of_neighbours_of_tag_eq D anchor M hinter
      (Fin.ext (hy.1.trans hz.1.symm)) hy.2 hz.2
  · intro x y z hx hy
    exact eq_of_neighbours_of_tag_eq D anchor M hinter
      (Fin.ext (Nat.succ.inj (hx.1.symm.trans hy.1)))
      (Set.inter_comm _ _ ▸ hx.2) (Set.inter_comm _ _ ▸ hy.2)

end CosetFragment

end

end RamseyGroups
