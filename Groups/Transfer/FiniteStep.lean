module

public import Groups.Transfer.HalesJewettStar
public import Groups.Transfer.TrackedProfiles
public import Groups.Transfer.VirtualFree
public import Groups.Transfer.FiniteApproximation

public section

/-!
# One finite step of subgroup-family transfer

A Hales–Jewett power supplies a star with a leaf for every combinatorial line.
The star profiles preserve bounded products by the separate geometric lemma.
A finite quotient preserves those profiles and keeps the Ramsey selection,
so the procedure can iterate inside finite groups.
-/

namespace RamseyGroups
namespace Transfer

open SubgroupProfile

/-- Bounded profile preservation for an amalgamation star. -/
@[expose] def HasStarProfilePreservation : Prop :=
  ∀ (I J G C D : Type) [Group G] [Group C] [Group D]
    (p : J → SubgroupProfile G D) (edge : J)
    (s : StarData (ι := I) (C := C) p edge) (L : ℕ)
    (h : ReflectsProducts p (2 * L)) (hL : 2 ≤ 2 * L),
      ReflectsProducts (s.liftedProfile h hL) L

namespace Stage
namespace TrackedProfiles

variable {D I J : Type} [Group D] {table : I → Subgroup D} {region : J → Subgroup D}
variable {A : Stage table} (s : TrackedProfiles A region)

def AvailableSection (j : J) : Set (region j →* (s.profile j).domain) :=
  {z | ∃ (i : I) (e : table i →* A.Host) (he : e ∈ A.lifts i) (h : region j ≤ table i),
    z = s.sectionHom j i e he h}

private theorem availableSection_correct (j : J) (z : s.AvailableSection j) (x : region j) :
    s.read j (z.1 x) = x := by
  obtain ⟨i, e, he, h, hz⟩ := z.2
  rw [hz]
  exact s.section_correct j i e he h x

private theorem availableSection_mem (j k : J) (z : s.AvailableSection j) (x : region j)
    (hx : (x : D) ∈ region k) : (z.1 x : A.Host) ∈ (s.profile k).domain := by
  obtain ⟨i, e, he, h, hz⟩ := z.2
  rw [hz]
  exact s.section_mem j k i e he h x hx

private theorem finite_lineType {α K : Type} [Finite α] [Finite K] :
    Finite (Combinatorics.Line α K) :=
  Finite.of_injective Combinatorics.Line.idxFun (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    change a = b at h
    subst b
    rfl)

theorem exists_finite_step [Finite J] (hFinite : ∀ j, Finite (region j))
    (preservation : HasStarProfilePreservation)
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d)
    {r L : ℕ} (hr : 0 < r) (hL : 1 ≤ L)
    (h : ReflectsProducts s.profile (2 * L)) (j : J) :
    ∃ B : Stage table, (∃ t : TrackedProfiles B region, ReflectsProducts t.profile L) ∧
      A.Focuses B r (region j) := by
  classical
  let α := s.AvailableSection j
  let _ : Finite (region j) := hFinite j
  let _ : Finite α := Finite.of_injective (fun z : α => (z.1 : region j → (s.profile j).domain))
    (fun _ _ h => Subtype.ext (MonoidHom.ext (congrFun h)))
  obtain ⟨K, hK, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension α (Fin r)
  let _ : Fintype K := hK
  obtain ⟨line, _⟩ := hj (fun _ => ⟨0, hr⟩)
  obtain ⟨k, hk⟩ := line.proper
  let full := halesJewettStar s.profile j k (s.read j) (region j).subtype (s.read_comp j)
    (fun z : α => z.1) (s.availableSection_correct j)
    (fun b z x hx => s.availableSection_mem j b z (s.read j x)
      (by change (s.profile j).value x ∈ region b; rw [h.agree (by omega) j b x x.2 hx]
          exact s.value_le b ⟨⟨x, hx⟩, rfl⟩))
  let _ : Finite (Combinatorics.Line α K) := finite_lineType
  have h2L : 2 ≤ 2 * L := by omega
  let p' := full.liftedProfile h h2L
  have hp' : ReflectsProducts p' L :=
    preservation _ _ _ _ _ s.profile j full L h h2L
  obtain ⟨F, fN, fI, fFree⟩ :=
    StarAmalgam.exists_normal_finiteIndex_free (c := full.attach)
      (l := fun _ : Combinatorics.Line α K => (s.profile j).domain.subtype) full.attach_inj
      (fun _ => (s.profile j).domain.subtype_injective)
  let _ : F.Normal := fN
  let _ : F.FiniteIndex := fI
  let _ : IsFreeGroup F := fFree
  have hcenter (b : J) (x : full.centerGroup b) : full.centerValue x ∈ region b := by
    have hm : (x.1 k : A.Host) ∈ (s.profile b).domain :=
      (Subgroup.mem_pi Set.univ).mp x.2 k (Set.mem_univ _)
    change (s.profile j).value (x.1 k) ∈ region b
    rw [h.agree h2L j b (x.1 k) (x.1 k).2 hm]
    exact s.value_le b ⟨⟨x.1 k, hm⟩, rfl⟩
  have small_mem (b : J) (x : full.SmallStar b) : full.smallValue h h2L b x ∈ region b := by
    induction x using StarAmalgam.induction_on_vertex with
    | hC y => rw [full.smallValue_center]; exact hcenter b y
    | hP a y => rw [full.smallValue_leaf]; exact s.value_le b ⟨y, rfl⟩
    | hMul y z hy hz => rw [map_mul]; exact (region b).mul_mem hy hz
  have range_le (b : J) : (p' b).value.range ≤ region b := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (MonoidHom.ofInjective (full.smallIntoFull_injective b)).surjective x
    rw [show (p' b).value _ = full.smallValue h h2L b y from full.liftedProfile_apply h h2L b y]
    exact small_mem b y
  have finiteRange (b : J) : Finite (p' b).value.range := by
    let _ := hFinite b
    exact Finite.of_injective (Subgroup.inclusion (range_le b))
      (Subgroup.inclusion_injective _)
  have fg (b : J) : (p' b).domain.FG := by
    let _ : Group.FG (full.SmallStar b) := StarAmalgam.finitelyGenerated
    change (full.smallIntoFull b).range.FG
    infer_instance
  obtain ⟨N, hreflect, hst, _⟩ :=
    exists_finite_profile_quotient_of_metricEPPA p' F eppa finiteRange fg hL hp' ∅
  let q := QuotientGroup.mk' N.toSubgroup
  let leaf := StarAmalgam.leaf full.attach
    (fun _ : Combinatorics.Line α K => (s.profile j).domain.subtype)
  let place (a : Combinatorics.Line α K) := q.comp (leaf a)
  let lifts (i : I) := {e : table i →* (full.FullStar ⧸ N.toSubgroup) |
    ∃ a f, f ∈ A.lifts i ∧ e = (place a).comp f}
  let B : Stage table := {
    Host := full.FullStar ⧸ N.toSubgroup
    lifts := lifts
    inhabited := fun i => by
      obtain ⟨f, hf⟩ := A.inhabited i
      exact ⟨(place line).comp f, line, f, hf, rfl⟩ }
  let u := imageProfiles hreflect hL
  have read_eq (b : J) (a : Combinatorics.Line α K) (x : (s.profile b).domain) :
      ∃ y : (u b).domain, (y : B.Host) = place a x ∧ (u b).value y = (s.profile b).value x := by
    let y := StarAmalgam.leaf (full.smallCenterAttach b) (full.smallLeafAttach b) a x
    let z := MonoidHom.ofInjective (full.smallIntoFull_injective b) y
    refine ⟨(p' b).imageMap q z, ?_, ?_⟩
    · change q (full.smallIntoFull b y) = q (leaf a x)
      rw [full.smallIntoFull_leaf]
    · have hq : (u b).value ((p' b).imageMap q z) = (p' b).value z := imageProfile_value_imageMap _ _ _ _
      rw [hq]
      exact (full.liftedProfile_apply h h2L b y).trans (full.smallValue_leaf h h2L b a x)
  have newDom (i : I) (b : J) (e : table i →* B.Host) (he : e ∈ B.lifts i)
      (x : table i) (hx : (x : D) ∈ region b) : e x ∈ (u b).domain := by
    obtain ⟨a, f, hf, rfl⟩ := he
    obtain ⟨y, hy, _⟩ := read_eq b a ⟨f x, s.domain_mem i b f hf x hx⟩
    exact hy ▸ y.2
  let t : TrackedProfiles B region := {
    profile := u
    value_le := by
      intro b y hy
      obtain ⟨z, rfl⟩ := hy
      obtain ⟨a, rfl⟩ := (p' b).imageMap_surjective q z
      have ht : (u b).value ((p' b).imageMap q a) = (p' b).value a :=
        imageProfile_value_imageMap _ _ _ _
      rw [ht]
      exact range_le b ⟨a, rfl⟩
    domain_mem := newDom
    value_eq := by
      intro i b e he x hx
      obtain ⟨a, f, hf, rfl⟩ := he
      obtain ⟨y, hy, hw⟩ := read_eq b a ⟨f x, s.domain_mem i b f hf x hx⟩
      have heq : (⟨place a (f x), newDom i b ((place a).comp f)
          ⟨a, f, hf, rfl⟩ x hx⟩ : (u b).domain) = y := Subtype.ext hy.symm
      exact (congrArg (u b).value heq).trans (hw.trans (s.value_eq i b f hf x hx)) }
  refine ⟨B, ⟨t, hst⟩, ?_⟩
  intro χ
  let liftWord (w : K → α) := q.comp ((StarAmalgam.center full.attach _).comp
    (wordHom (fun z : α => z.1) w))
  obtain ⟨a, c, ha⟩ := hj (fun w => χ (Set.range (liftWord w)))
  refine ⟨place a, fun i e he => ⟨a, e, he, rfl⟩, c, ?_⟩
  intro i hi f hf
  let z : α := ⟨s.sectionHom j i f hf hi, i, f, hf, hi, rfl⟩
  have hab : ((place a).comp f).comp (Subgroup.inclusion hi) = liftWord (a z) := by
    apply MonoidHom.ext
    intro x
    have hword := congrArg (fun m : region j →* (K → (s.profile j).domain) => m x)
      (lineHom_comp_section a (s.read j) (fun u : α => u.1) (s.availableSection_correct j) z)
    have hedge := congrArg (fun m : (s.profile j).domain →* full.FullStar => m (z.1 x))
      (StarAmalgam.center_comp_eq_leaf_comp full.attach _ a)
    change q (leaf a (z.1 x : A.Host)) =
      q (StarAmalgam.center full.attach _ (wordHom (fun u : α => u.1) (a z) x))
    rw [← hword]
    exact congrArg q hedge.symm
  rw [hab]
  exact ha z

end TrackedProfiles
end Stage
end Transfer
end RamseyGroups
