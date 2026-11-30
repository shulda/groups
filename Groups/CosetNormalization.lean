module

public import Groups.CosetOverlaps
public import Groups.OverlapNormalization

@[expose] public section

namespace RamseyGroups

open AllowedOverlap

universe u v w z

section TraceTransport

variable {A : Type u} {B : Type v} {X I : Type w} {G : Type z} [Group G]
variable (carriers : I → Set X) (groupOn : Set I → Subgroup G)

local notation "supportGroup" => (fun x : X => groupOn (Set.ofPred (fun i => x ∈ carriers i)))

/-- The preimage of a common trace in a lifted chart is the preimage of its
projected carrier in the original chart. -/
theorem chartAt_preimage_trace (j : B ↪ X) (g : G) {T : Set (CosetPoint supportGroup)}
    (hT : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) j g)) :
    CosetPoint.chartAt (H := supportGroup) j g ⁻¹' T = j ⁻¹' (CosetPoint.vertex '' T) := by
  ext a
  change CosetPoint.chartAt (H := supportGroup) j g a ∈ T ↔ j a ∈ CosetPoint.vertex '' T
  constructor
  · intro ha
    exact ⟨_, ha, rfl⟩
  · rintro ⟨x, hx, hxa⟩
    obtain ⟨b, hb⟩ := hT hx
    have he : b = a := j.injective ((congrArg CosetPoint.vertex hb).trans hxa)
    exact he ▸ hb.symm ▸ hx

/-- A common trace has a common representative at each chart's position.
Consequently the position difference is supported by every base vertex of
the trace. -/
theorem common_trace_difference {j k : B ↪ X} {g h : G} {T : Set (CosetPoint supportGroup)}
    (hTj : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) j g))
    (hTk : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) k h))
    {x : X} (hx : x ∈ CosetPoint.vertex '' T) :
    g⁻¹ * h ∈ supportGroup x := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨a, ha⟩ := hTj hz
  obtain ⟨b, hb⟩ := hTk hz
  have he : CosetPoint.ofPosition (H := supportGroup) (j a) g = CosetPoint.ofPosition (k b) h := ha.trans hb.symm
  have hmem := (CosetPoint.ofPosition_eq_iff.1 he).2
  rw [← congrArg CosetPoint.vertex ha]
  exact hmem

/-- In a coset lift, agreement persists if the first chart agrees on the
projected trace with every marked chart supporting that trace. -/
theorem agreesOn_coset_lift [Finite B] [Fintype I] {marks : Set (A ↪ B)}
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    (hfull : groupOn Set.univ = ⊤)
    {j k : B ↪ X} {g h : G} {T : Set (CosetPoint supportGroup)}
    (hTj : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) j g))
    (hTk : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) k h))
    (hagrees : AgreesOn j k marks (CosetPoint.vertex '' T))
    (hsupport : ∀ i, (CosetPoint.vertex '' T) ⊆ carriers i →
      j '' domainClosure marks (j ⁻¹' (CosetPoint.vertex '' T)) ⊆ carriers i) :
    AgreesOn (CosetPoint.chartAt (H := supportGroup) j g) (CosetPoint.chartAt (H := supportGroup) k h) marks T := by
  let S := CosetPoint.vertex '' T
  have hgroup : g⁻¹ * h ∈ groupOn Set.univ := by rw [hfull]; trivial
  have hmem (a : B) (ha : a ∈ domainClosure marks (j ⁻¹' S)) :
      g⁻¹ * h ∈ supportGroup (j a) := by
    apply (mem_groupOn_iff_leastSupport hinter hgroup _).2
    intro i hi
    apply hsupport i _ ⟨a, ha, rfl⟩
    intro x hx
    exact hi {i | x ∈ carriers i} (common_trace_difference carriers groupOn hTj hTk hx)
  have he : (fun a b => a ∈ domainClosure marks ((CosetPoint.chartAt (H := supportGroup) j g) ⁻¹' T) ∧
        CosetPoint.chartAt (H := supportGroup) j g a = CosetPoint.chartAt (H := supportGroup) k h b) =
      (fun a b => a ∈ domainClosure marks (j ⁻¹' S) ∧ j a = k b) := by
    funext a b
    rw [chartAt_preimage_trace carriers groupOn j g hTj]
    apply propext
    change (a ∈ domainClosure marks (j ⁻¹' S) ∧
        CosetPoint.ofPosition (H := supportGroup) (j a) g = CosetPoint.ofPosition (k b) h) ↔ _
    rw [CosetPoint.ofPosition_eq_iff]
    exact ⟨fun ⟨ha, hab, _⟩ => ⟨ha, hab⟩, fun ⟨ha, hab⟩ => ⟨ha, hab, hmem a ha⟩⟩
  constructor
  · rw [he]
    exact hagrees.allowed
  · intro a ha
    rw [chartAt_preimage_trace carriers groupOn j g hTj] at ha
    obtain ⟨b, hb⟩ := hagrees.covers a ha
    exact ⟨b, CosetPoint.ofPosition_eq_iff.2 ⟨hb, hmem a ha⟩⟩

/-- Support closure follows from agreement with the chart of the mark. -/
theorem closed_trace_in_mark [Finite B] {marks : Set (A ↪ B)}
    {j k : B ↪ X} {q : A ↪ B} (hq : q ∈ marks) {S : Set X}
    (hS : S ⊆ Set.range (fun a => k (q a))) (hSj : S ⊆ Set.range j)
    (hagrees : AgreesOn j k marks S) :
    j '' domainClosure marks (j ⁻¹' S) ⊆ Set.range (fun a => k (q a)) := by
  have hSk : S ⊆ Set.range k := fun x hx => by
    obtain ⟨a, ha⟩ := hS hx
    exact ⟨q a, ha⟩
  rw [hagrees.image_closure hSj hSk]
  rintro x ⟨b, hb, rfl⟩
  have hpre : k ⁻¹' S ⊆ Set.range q := by
    intro t ht
    obtain ⟨a, ha⟩ := hS ht
    exact ⟨a, k.injective ha⟩
  obtain ⟨a, rfl⟩ := domainClosure_subset (allowed_domain_of_mark hq) hpre hb
  exact ⟨a, rfl⟩

/-- At one position every old agreement transports directly to the coset lift. -/
theorem agreesOn_coset_same_position {marks : Set (A ↪ B)}
    {j k : B ↪ X} {g : G} {T : Set (CosetPoint supportGroup)}
    (hTj : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) j g))
    (hagrees : AgreesOn j k marks (CosetPoint.vertex '' T)) :
    AgreesOn (CosetPoint.chartAt (H := supportGroup) j g) (CosetPoint.chartAt (H := supportGroup) k g) marks T := by
  constructor
  · have he : (fun a b => a ∈ domainClosure marks ((CosetPoint.chartAt (H := supportGroup) j g) ⁻¹' T) ∧
        CosetPoint.chartAt (H := supportGroup) j g a = CosetPoint.chartAt (H := supportGroup) k g b) =
        (fun a b => a ∈ domainClosure marks (j ⁻¹' (CosetPoint.vertex '' T)) ∧ j a = k b) := by
      funext a b
      rw [chartAt_preimage_trace carriers groupOn j g hTj]
      apply propext
      change (_ ∧ CosetPoint.ofPosition (H := supportGroup) (j a) g = CosetPoint.ofPosition (k b) g) ↔ _
      rw [CosetPoint.ofPosition_eq_iff]
      simp
    rw [he]
    exact hagrees.allowed
  · intro a ha
    rw [chartAt_preimage_trace carriers groupOn j g hTj] at ha
    obtain ⟨b, hb⟩ := hagrees.covers a ha
    exact ⟨b, CosetPoint.ofPosition_eq_iff.2 ⟨hb, by simp⟩⟩

/-- If all marks containing a projected common trace are private, the two
charts can only meet on the trace at the same position. -/
theorem positions_eq_of_private_trace [Fintype I]
    (hinter : ∀ D E, groupOn D ⊓ groupOn E = groupOn (D ∩ E))
    (hfull : groupOn Set.univ = ⊤)
    {privates : Set I} (hprivate : groupOn privates = ⊥)
    {j k : B ↪ X} {g h : G} {T : Set (CosetPoint supportGroup)}
    (hTj : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) j g))
    (hTk : T ⊆ Set.range (CosetPoint.chartAt (H := supportGroup) k h))
    (htr : ∀ i, (CosetPoint.vertex '' T) ⊆ carriers i → i ∈ privates) : g = h := by
  have hgroup : g⁻¹ * h ∈ groupOn Set.univ := by rw [hfull]; trivial
  have hmem : g⁻¹ * h ∈ groupOn privates :=
    (mem_groupOn_iff_leastSupport hinter hgroup _).2
      (fun i hi => htr i (fun x hx =>
        hi {i | x ∈ carriers i} (common_trace_difference carriers groupOn hTj hTk hx)))
  rw [hprivate, Subgroup.mem_bot] at hmem
  exact inv_mul_eq_one.mp hmem

end TraceTransport

end RamseyGroups
