module

public import Groups.Acyclic.CayleyChain
public import Groups.Acyclic.FragmentChain
import Mathlib.Tactic.Group

public section

/-!
# Equivariance of a chain restricted to a subalphabet

A saturated path of smaller cosets is a chain in its own right. Its inclusion
in the original chain commutes with the action of all retained letters.
-/

namespace RamseyGroups.CayleyChain

open scoped Pointwise

universe u v

variable {I : Type u} {G : Type v} [Group G] {n : ℕ}
variable (s : I → G) (D : Fin n → Set I) (anchor : Fin n → G)

/-- The length, original offset, and chosen anchors of a restricted chain. -/
structure FragmentInterval (M : Set I) where
  size : ℕ
  offset : ℕ
  bound : offset + size ≤ n
  base : Fin size → G
  in_block : ∀ (i : Fin size), base i ∈ anchor ⟨offset + i, by omega⟩ • (alphabetSubgroup s (D ⟨offset + i, by omega⟩) : Set G)
  saturated : ∀ (i : Fin size) (j : Fin n) (x : G),
    (j.val + 1 = offset + i.val ∨ offset + i.val + 1 = j.val) →
    x ∈ base i • (alphabetSubgroup s (D ⟨offset + i, by omega⟩ ∩ M) : Set G) →
    x ∈ anchor j • (alphabetSubgroup s (D j) : Set G) →
    ∃ (k : Fin size), offset + k.val = j.val ∧ x ∈ base k • (alphabetSubgroup s (D j ∩ M) : Set G)
  adjacent : ∀ (i j : Fin size), j.val = i.val + 1 →
    ((base i • (alphabetSubgroup s (D ⟨offset + i, by omega⟩ ∩ M) : Set G)) ∩
      (base j • (alphabetSubgroup s (D ⟨offset + j, by omega⟩ ∩ M) : Set G))).Nonempty

namespace FragmentInterval

variable {s D anchor} {M : Set I} (A : FragmentInterval s D anchor M)

/-- The original index of a restricted block. -/
def index (i : Fin A.size) : Fin n := ⟨A.offset + i, by have := A.bound; omega⟩

@[expose] def masks (i : Fin A.size) : Set I := D (A.index i) ∩ M

theorem index_injective : Function.Injective A.index := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change A.offset + i.val = A.offset + j.val at h'
  omega

theorem index_succ_iff {i j : Fin A.size} :
    (A.index j).val = (A.index i).val + 1 ↔ j.val = i.val + 1 := by
  change A.offset + j.val = A.offset + i.val + 1 ↔ j.val = i.val + 1
  omega

variable (hinter : ∀ U V, alphabetSubgroup s U ⊓ alphabetSubgroup s V = alphabetSubgroup s (U ∩ V))

include hinter in
theorem subset_block (i : Fin A.size) :
    A.base i • (alphabetSubgroup s (A.masks i) : Set G) ⊆ anchor (A.index i) • (alphabetSubgroup s (D (A.index i)) : Set G) := by
  intro x hx
  apply (mem_leftCoset_iff _).2
  rw [← mul_inv_cancel_left (A.base i) x, ← mul_assoc]
  exact (alphabetSubgroup s (D (A.index i))).mul_mem ((mem_leftCoset_iff _).1 (A.in_block i))
    (subgroupOn_monotone hinter Set.inter_subset_left ((mem_leftCoset_iff _).1 hx))

variable (hdisjoint : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
  ¬ ∃ x : G, x ∈ anchor i • (alphabetSubgroup s (D i) : Set G) ∧ x ∈ anchor j • (alphabetSubgroup s (D j) : Set G) ∧
    x ∈ anchor k • (alphabetSubgroup s (D k) : Set G))

include hinter hdisjoint in
theorem disjoint (i j k : Fin A.size) (hij : j.val = i.val + 1) (hjk : k.val = j.val + 1) :
    ¬ ∃ x : G, x ∈ A.base i • (alphabetSubgroup s (A.masks i) : Set G) ∧
      x ∈ A.base j • (alphabetSubgroup s (A.masks j) : Set G) ∧ x ∈ A.base k • (alphabetSubgroup s (A.masks k) : Set G) := by
  rintro ⟨x, hi, hj, hk⟩
  exact hdisjoint (A.index i) (A.index j) (A.index k)
    (A.index_succ_iff.mpr hij) (A.index_succ_iff.mpr hjk)
    ⟨x, A.subset_block hinter i hi, A.subset_block hinter j hj, A.subset_block hinter k hk⟩

/-- The raw embedding before identifying consecutive block seams. -/
def raw (x : Raw s A.masks A.base) : Raw s D anchor :=
  ⟨A.index x.1, x.2.1, A.subset_block hinter x.1 x.2.2⟩

theorem raw_injective : Function.Injective (A.raw hinter) := by
  intro x y heq
  exact raw_ext _ _ _ (A.index_injective (congrArg Sigma.fst heq))
    (congrArg (fun z : Raw s D anchor => z.2.1) heq)

theorem identified_raw_iff (x y : Raw s A.masks A.base) :
    (seams s D anchor hdisjoint).identified (A.raw hinter x) (A.raw hinter y) ↔
      (seams s A.masks A.base (A.disjoint hinter hdisjoint)).identified x y := by
  have hf (a b : Raw s A.masks A.base) :
      (seams s D anchor hdisjoint).seam (A.raw hinter a) (A.raw hinter b) ↔
        (seams s A.masks A.base (A.disjoint hinter hdisjoint)).seam a b := by
    change (A.index b.1).val = (A.index a.1).val + 1 ∧ a.2.1 = b.2.1 ↔ _
    exact and_congr_left' A.index_succ_iff
  unfold ChainSeams.identified
  rw [hf, hf, (A.raw_injective hinter).eq_iff]

/-- The embedding of the restricted chain into the original chain. -/
@[expose] def vertexMap : Vertices s A.masks A.base (A.disjoint hinter hdisjoint) ↪
    Vertices s D anchor hdisjoint where
  toFun := Quotient.map (A.raw hinter) (fun x y h => (A.identified_raw_iff hinter hdisjoint x y).mpr h)
  inj' := by
    intro x y heq
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((A.identified_raw_iff hinter hdisjoint _ _).mp (Quotient.exact heq))

/-- Every original raw point that belongs to the image of the interval
has a representative in that interval. -/
theorem raw_preimage {x : Raw s A.masks A.base} {y : Raw s D anchor}
    (h : (seams s D anchor hdisjoint).identified (A.raw hinter x) y) :
    ∃ z, A.raw hinter z = y ∧
      (seams s A.masks A.base (A.disjoint hinter hdisjoint)).identified z x := by
  rcases h with rfl | ⟨hstep, hval⟩ | ⟨hstep, hval⟩
  · exact ⟨x, rfl, Or.inl rfl⟩
  · change y.1.val = A.offset + x.1.val + 1 at hstep
    change x.2.1 = y.2.1 at hval
    obtain ⟨k, hk, hmem⟩ := A.saturated x.1 y.1 y.2.1 (Or.inr hstep.symm) (hval ▸ x.2.2) y.2.2
    have hki : A.index k = y.1 := Fin.ext hk
    let z : Raw s A.masks A.base := ⟨k, y.2.1, by simpa only [masks, hki] using hmem⟩
    have hzy : A.raw hinter z = y := raw_ext _ _ _ hki rfl
    refine ⟨z, hzy, (A.identified_raw_iff hinter hdisjoint z x).mp ?_⟩
    rw [hzy]
    exact Or.inr (Or.inr ⟨hstep, hval⟩)
  · change A.offset + x.1.val = y.1.val + 1 at hstep
    change y.2.1 = x.2.1 at hval
    obtain ⟨k, hk, hmem⟩ := A.saturated x.1 y.1 y.2.1 (Or.inl hstep.symm) (hval.symm ▸ x.2.2) y.2.2
    have hki : A.index k = y.1 := Fin.ext hk
    let z : Raw s A.masks A.base := ⟨k, y.2.1, by simpa only [masks, hki] using hmem⟩
    have hzy : A.raw hinter z = y := raw_ext _ _ _ hki rfl
    refine ⟨z, hzy, (A.identified_raw_iff hinter hdisjoint z x).mp ?_⟩
    rw [hzy]
    exact Or.inr (Or.inl ⟨hstep, hval⟩)

variable (hinv : ∀ a, s a * s a = 1)

/-- Equivariance of the interval embedding on every letter of its alphabet. -/
theorem vertexMap_letter {a : I} (ha : a ∈ M)
    (v : Vertices s A.masks A.base (A.disjoint hinter hdisjoint)) :
    A.vertexMap hinter hdisjoint
      (representation s A.masks A.base (A.disjoint hinter hdisjoint) hinv (FreeGroup.of a) v) =
    representation s D anchor hdisjoint hinv (FreeGroup.of a) (A.vertexMap hinter hdisjoint v) := by
  simp only [representation, FreeGroup.lift_apply_of]
  apply ChainSeams.OpenInvolution.glue_equivariant _ _ _ (A.raw hinter) (fun _ => rfl)
  · intro x hx
    rw [mem_letterInvolution_supported] at hx ⊢
    exact hx.1
  · intro x hx
    rw [mem_letterInvolution_supported] at hx
    apply raw_ext _ _ _
    · change A.index ((letterInvolution s A.masks A.base (A.disjoint hinter hdisjoint) hinv a).perm x).1 =
        ((letterInvolution s D anchor hdisjoint hinv a).perm (A.raw hinter x)).1
      rw [letterInvolution_tag, letterInvolution_tag]
      rfl
    · change ((letterInvolution s A.masks A.base (A.disjoint hinter hdisjoint) hinv a).perm x).2.1 =
        ((letterInvolution s D anchor hdisjoint hinv a).perm (A.raw hinter x)).2.1
      rw [letterInvolution_value _ _ _ _ _ a x hx,
        letterInvolution_value _ _ _ _ _ a (A.raw hinter x) hx.1]
      rfl
  · intro w
    induction w using Quotient.inductionOn with
    | _ x =>
      intro y hy he
      obtain ⟨z, hz, hzx⟩ := A.raw_preimage hinter hdisjoint (Quotient.exact he.symm)
      rw [mem_letterInvolution_supported] at hy
      refine ⟨z, (mem_letterInvolution_supported ..).mpr ⟨?_, ha⟩, Quotient.sound hzx⟩
      change a ∈ D (A.raw hinter z).1
      rwa [hz]

/-- Equivariance extends from letters to all words over the retained alphabet. -/
theorem vertexMap_word {w : FreeGroup I} (hw : w ∈ alphabetSubgroup FreeGroup.of M)
    (v : Vertices s A.masks A.base (A.disjoint hinter hdisjoint)) :
    A.vertexMap hinter hdisjoint
      (representation s A.masks A.base (A.disjoint hinter hdisjoint) hinv w v) =
    representation s D anchor hdisjoint hinv w (A.vertexMap hinter hdisjoint v) := by
  let f := A.vertexMap hinter hdisjoint
  let ρ := representation s A.masks A.base (A.disjoint hinter hdisjoint) hinv
  let σ := representation s D anchor hdisjoint hinv
  change f (ρ w v) = σ w (f v)
  revert v
  refine Subgroup.closure_induction (p := fun w _ => ∀ v, f (ρ w v) = σ w (f v))
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, ha, rfl⟩ v
    exact A.vertexMap_letter hinter hdisjoint hinv ha v
  · exact fun v => by simp
  · intro x y _ _ hx hy v
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hy]
  · intro x _ hx v
    apply (σ x).injective
    rw [← hx, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply]

include hinter in
/-- Every connected fragment interval lies in one coset of the retained alphabet. -/
theorem exists_leftCoset : ∃ g : G,
    ∀ i, A.base i ∈ g • (alphabetSubgroup s M : Set G) := by
  by_cases h : 0 < A.size
  · let i₀ : Fin A.size := ⟨0, h⟩
    refine ⟨A.base i₀, ?_⟩
    intro ⟨k, hk⟩
    induction k with
    | zero => exact mem_own_leftCoset (alphabetSubgroup s M).toSubmonoid _
    | succ k ih =>
      let i : Fin A.size := ⟨k, by omega⟩
      let j : Fin A.size := ⟨k+1, hk⟩
      obtain ⟨x, hix, hjx⟩ := A.adjacent i j rfl
      have hM (i : Fin A.size) :
          alphabetSubgroup s (A.masks i) ≤ alphabetSubgroup s M :=
        subgroupOn_monotone hinter Set.inter_subset_right
      have hix' := hM i ((mem_leftCoset_iff _).1 hix)
      have hjx' := hM j ((mem_leftCoset_iff _).1 hjx)
      have hgi := (mem_leftCoset_iff _).1 (ih (by omega))
      apply (mem_leftCoset_iff _).2
      have he :
          (A.base i₀)⁻¹ * A.base j = ((A.base i₀)⁻¹ * A.base i) *
            ((A.base i)⁻¹ * x) * ((A.base j)⁻¹ * x)⁻¹ := by
        group
      rw [he]
      exact (alphabetSubgroup s M).mul_mem
        ((alphabetSubgroup s M).mul_mem hgi hix') ((alphabetSubgroup s M).inv_mem hjx')
  · exact ⟨1, fun i => (h (Nat.zero_lt_of_lt i.isLt)).elim⟩

include hinter in
/-- A neighbouring fragment of a block carrying the whole retained alphabet
is contained in that block. -/
theorem subset_full_block {i j : Fin A.size} (hfull : A.masks i = M)
    (h : j.val + 1 = i.val ∨ i.val + 1 = j.val) :
    A.base j • (alphabetSubgroup s (A.masks j) : Set G) ⊆
      A.base i • (alphabetSubgroup s (A.masks i) : Set G) := by
  have hi : (A.base j • (alphabetSubgroup s (A.masks j) : Set G) ∩
      A.base i • (alphabetSubgroup s (A.masks i) : Set G)).Nonempty := by
    rcases h with h | h
    · exact A.adjacent j i h.symm
    · rw [Set.inter_comm]
      exact A.adjacent i j h.symm
  obtain ⟨x, hjx, hix⟩ := hi
  rw [(leftCoset_eq_iff (alphabetSubgroup s (A.masks j))).mpr ((mem_leftCoset_iff _).1 hjx),
    (leftCoset_eq_iff (alphabetSubgroup s (A.masks i))).mpr ((mem_leftCoset_iff _).1 hix)]
  intro y hy
  apply (mem_leftCoset_iff _).2
  have hle : A.masks j ⊆ A.masks i := hfull.symm ▸ Set.inter_subset_right
  exact subgroupOn_monotone hinter hle ((mem_leftCoset_iff _).1 hy)

include hinter hdisjoint in
/-- If an interval contains a full-alphabet block, every vertex has a
representative in that block. A second seam beyond a neighbouring fragment
would contradict disjointness of the entry and exit seams. -/
theorem represented_in_full_block (i : Fin A.size) (hfull : A.masks i = M)
    (v : Vertices s A.masks A.base (A.disjoint hinter hdisjoint)) :
    ∃ x, v = point s A.masks A.base (A.disjoint hinter hdisjoint) i x := by
  induction v using Quotient.inductionOn with
  | _ y =>
    let j := y.1
    have hbound : i.val < A.size := i.isLt
    have hbound' : j.val < A.size := j.isLt
    have hleft : ¬ i.val + 2 ≤ j.val := by
      intro h
      let a : Fin A.size := ⟨i.val + 1, by omega⟩
      let b : Fin A.size := ⟨i.val + 2, by omega⟩
      obtain ⟨x, hxa, hxb⟩ := A.adjacent a b rfl
      exact A.disjoint hinter hdisjoint i a b rfl rfl
        ⟨x, A.subset_full_block hinter hfull (Or.inr rfl) hxa, hxa, hxb⟩
    have hright : ¬ j.val + 2 ≤ i.val := by
      intro h
      let a : Fin A.size := ⟨i.val - 2, by omega⟩
      let b : Fin A.size := ⟨i.val - 1, by omega⟩
      have ha : b.val = a.val + 1 := by dsimp [a, b]; omega
      have hb : i.val = b.val + 1 := by dsimp [b]; omega
      obtain ⟨x, hxa, hxb⟩ := A.adjacent a b ha
      exact A.disjoint hinter hdisjoint a b i ha hb
        ⟨x, hxa, hxb, A.subset_full_block hinter hfull (Or.inl hb.symm) hxb⟩
    by_cases h : j.val = i.val
    · have he : j = i := Fin.ext h
      cases y with
      | mk k x =>
        change k = i at he
        subst k
        exact ⟨x, rfl⟩
    · have hnear : j.val + 1 = i.val ∨ i.val + 1 = j.val := by omega
      let x : ↥(A.base i • (alphabetSubgroup s (A.masks i) : Set G)) :=
        ⟨y.2.1, A.subset_full_block hinter hfull hnear y.2.2⟩
      refine ⟨x, Quotient.sound ?_⟩
      rcases hnear with h | h
      · exact Or.inr (Or.inl ⟨h.symm, rfl⟩)
      · exact Or.inr (Or.inr ⟨h.symm, rfl⟩)

end FragmentInterval

section Existence

private theorem consecutive_index_offset {m n : ℕ} (f : Fin m → Fin n) (h0 : 0 < m)
    (hstep : ∀ (i j : Fin m), j.val = i.val + 1 → (f j).val = (f i).val + 1) :
    ∀ i : Fin m, (f i).val = (f ⟨0, h0⟩).val + i.val := by
  intro ⟨j, hj⟩
  induction j with
  | zero => rfl
  | succ j ih =>
      have hj' : j < m := by omega
      rw [hstep ⟨j, hj'⟩ ⟨j + 1, hj⟩ rfl, ih hj']
      rfl

/-- Every point of the original chain lies in a saturated interval of
subalphabet fragments. -/
theorem exists_fragmentInterval (M : Set I)
    (hinter : ∀ U V, alphabetSubgroup s U ⊓ alphabetSubgroup s V = alphabetSubgroup s (U ∩ V))
    (x : Raw s D anchor) :
    ∃ (A : FragmentInterval s D anchor M) (y : Raw s A.masks A.base),
      A.raw hinter y = x := by
  classical
  let F : CosetFragment (alphabetSubgroup s) D anchor M :=
    CosetFragment.ofPoint D anchor M x.1 x.2.1 x.2.2
  obtain ⟨L, hF, hL, hsat⟩ := CosetFragment.exists_fragment_chain D anchor M hinter F
  have h0 : 0 < L.length := List.length_pos_of_mem hF
  let offset := (L.get ⟨0, h0⟩).tag.val
  have hstep (i j : Fin L.length) (hij : j.val = i.val + 1) :
      CosetFragment.Adjacent D anchor M (L.get i) (L.get j) := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    change j = i + 1 at hij
    subst j
    exact List.isChain_iff_getElem.mp hL i hj
  have htag (i : Fin L.length) : (L.get i).tag.val = offset + i.val :=
    consecutive_index_offset (fun i => (L.get i).tag) h0 (fun i j h => (hstep i j h).1) i
  have hbound : offset + L.length ≤ n := by
    have h := htag ⟨L.length - 1, by omega⟩
    have hlt := (L.get ⟨L.length - 1, by omega⟩).tag.isLt
    change (L.get ⟨L.length - 1, by omega⟩).tag.val = offset + (L.length - 1) at h
    omega
  have ht (i : Fin L.length) : (L.get i).tag = ⟨offset + i, by omega⟩ := Fin.ext (htag i)
  let base (i : Fin L.length) : G := (L.get i).isCoset.choose
  have hbase (i : Fin L.length) :
      base i ∈ anchor (L.get i).tag • (alphabetSubgroup s (D (L.get i).tag) : Set G) :=
    (L.get i).isCoset.choose_spec.1
  have hfr (i : Fin L.length) : (L.get i).carrier = base i •
      (alphabetSubgroup s (D ⟨offset + i, by omega⟩ ∩ M) : Set G) := by
    rw [← ht]
    exact (L.get i).isCoset.choose_spec.2
  let A : FragmentInterval s D anchor M := {
    size := L.length
    offset := offset
    bound := hbound
    base := base
    in_block := fun i => ht i ▸ hbase i
    saturated := by
      intro i j z hj hi hz
      let H : CosetFragment (alphabetSubgroup s) D anchor M :=
        CosetFragment.ofPoint D anchor M j z hz
      have hzH : z ∈ H.carrier := CosetFragment.mem_ofPoint D anchor M j z hz
      have hi' : z ∈ (L.get i).carrier := (hfr i).symm ▸ hi
      have hH : H ∈ L := by
        apply hsat _ (List.get_mem L i)
        rcases hj with hj | hj
        · exact Or.inr ⟨(htag i).trans hj.symm, z, hzH, hi'⟩
        · exact Or.inl ⟨hj.symm.trans (congrArg (· + 1) (htag i)).symm, z, hi', hzH⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hH
      have hj' : (L.get k).tag = j := congrArg CosetFragment.tag hk
      have hval : offset + k.val = j.val := (htag k).symm.trans (congrArg Fin.val hj')
      have hkfr := hfr k
      rw [show (⟨offset + k.val, by omega⟩ : Fin n) = j from Fin.ext hval] at hkfr
      exact ⟨k, hval, hkfr ▸ (hk.symm ▸ hzH)⟩
    adjacent := by
      intro i j h
      rw [← hfr i, ← hfr j]
      exact (hstep i j h).2
  }
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hF
  have hind : A.index i = x.1 := (ht i).symm.trans (congrArg CosetFragment.tag hi)
  have hmemF : x.2.1 ∈ F.carrier := CosetFragment.mem_ofPoint D anchor M _ _ _
  have hmem : x.2.1 ∈ A.base i • (alphabetSubgroup s (A.masks i) : Set G) :=
    hfr i ▸ (hi.symm ▸ hmemF)
  exact ⟨A, ⟨i, x.2.1, hmem⟩, raw_ext _ _ _ hind rfl⟩

end Existence

end RamseyGroups.CayleyChain
