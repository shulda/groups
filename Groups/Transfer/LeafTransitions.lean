module

public import Groups.Transfer.Profiles

@[expose] public section

/-!
# The cost of a closed circuit at a leaf of the amalgam

A transition through a leaf has a syllable from one of the profiled subgroups,
together with two corrections in the attaching edge subgroup. In a cyclic
product of transitions, the outgoing correction of each transition and the
incoming correction of the next combine inside that same edge subgroup.
Consequently a circuit of length at most `L` can be checked using the
bounded-product condition at length `2 * L`.
-/

namespace RamseyGroups
namespace SubgroupProfile

variable {ι G D : Type*} [Group G] [Group D]
variable (p : ι → SubgroupProfile G D) (edge : ι)

/-- The three factors of a transition through a leaf group. -/
structure LeafTransition where
  before : (p edge).domain
  middle : Syllable p
  after : (p edge).domain

namespace LeafTransition

variable {p edge}

/-- The product of a transition in the leaf group. -/
def source (t : LeafTransition p edge) : G :=
  (t.before : G) * (t.middle.2 : G) * (t.after : G)

/-- The product assigned to a transition by the profiles. -/
def target (t : LeafTransition p edge) : D :=
  (p edge).value t.before * (p t.middle.1).value t.middle.2 * (p edge).value t.after

/-- Traversing the same transition in the opposite direction. -/
def reverse (t : LeafTransition p edge) : LeafTransition p edge where
  before := t.after⁻¹
  middle := ⟨t.middle.1, t.middle.2⁻¹⟩
  after := t.before⁻¹

@[simp]
theorem source_reverse (t : LeafTransition p edge) : t.reverse.source = t.source⁻¹ := by
  simp [reverse, source, mul_assoc]

@[simp]
theorem target_reverse (t : LeafTransition p edge) : t.reverse.target = t.target⁻¹ := by
  have hm := map_inv (p t.middle.1).value t.middle.2
  change (p edge).value t.after⁻¹ * (p t.middle.1).value t.middle.2⁻¹ *
    (p edge).value t.before⁻¹ = t.target⁻¹
  rw [hm]
  simp [target, mul_assoc]

private def firstCorrection (suffix : (p edge).domain) :
    List (LeafTransition p edge) → (p edge).domain
  | [] => suffix
  | t :: _ => t.before

private def compressed (suffix : (p edge).domain) :
    List (LeafTransition p edge) → List (Syllable p)
  | [] => []
  | t :: rest => t.middle :: ⟨edge, t.after * firstCorrection suffix rest⟩ ::
      compressed suffix rest

@[simp]
private theorem length_compressed (suffix : (p edge).domain) (ts : List (LeafTransition p edge)) :
    (compressed suffix ts).length = 2 * ts.length := by
  induction ts with
  | nil => simp [compressed]
  | cons t ts ih => simp [compressed, ih, Nat.mul_succ, Nat.add_assoc]

private theorem source_compressed (suffix : (p edge).domain) (ts : List (LeafTransition p edge)) :
    (ts.map source).prod * (suffix : G) =
      (firstCorrection suffix ts : G) * sourceProduct (compressed suffix ts) := by
  induction ts with
  | nil => simp [firstCorrection, compressed, sourceProduct]
  | cons t ts ih =>
    change (t.source * (ts.map source).prod) * (suffix : G) =
      (t.before : G) * ((t.middle.2 : G) *
        (((t.after * firstCorrection suffix ts : (p edge).domain) : G) *
          sourceProduct (compressed suffix ts)))
    rw [mul_assoc, ih]
    simp [source, mul_assoc]

private theorem target_compressed (suffix : (p edge).domain) (ts : List (LeafTransition p edge)) :
    (ts.map target).prod * (p edge).value suffix =
      (p edge).value (firstCorrection suffix ts) * targetProduct (compressed suffix ts) := by
  induction ts with
  | nil => simp [firstCorrection, compressed, targetProduct]
  | cons t ts ih =>
    change (t.target * (ts.map target).prod) * (p edge).value suffix =
      (p edge).value t.before * ((p t.middle.1).value t.middle.2 *
        ((p edge).value (t.after * firstCorrection suffix ts) *
          targetProduct (compressed suffix ts)))
    rw [mul_assoc, ih]
    simp [target, map_mul, mul_assoc]

/-- At a leaf, at most two syllables per visit are needed to check a closed
circuit. All transitions use the same attaching edge subgroup. -/
theorem targetProduct_eq_one {L : ℕ} (h : ReflectsProducts p (2 * L))
    (ts : List (LeafTransition p edge)) (hlen : ts.length ≤ L)
    (hs : (ts.map source).prod = 1) : (ts.map target).prod = 1 := by
  cases ts with
  | nil => rfl
  | cons t rest =>
    let ts := t :: rest
    have hs' := source_compressed t.before ts
    change (ts.map source).prod = 1 at hs
    rw [hs, one_mul] at hs'
    change (t.before : G) = (t.before : G) * sourceProduct (compressed t.before ts) at hs'
    have hprod : sourceProduct (compressed t.before ts) = 1 := by
      apply mul_left_cancel (a := (t.before : G))
      simpa only [mul_one] using hs'.symm
    have htarget := h (compressed t.before ts)
      (by rw [length_compressed]; exact Nat.mul_le_mul_left 2 hlen) hprod
    have ht := target_compressed t.before ts
    change (ts.map target).prod * (p edge).value t.before =
      (p edge).value t.before * targetProduct (compressed t.before ts) at ht
    rw [htarget, mul_one] at ht
    apply mul_right_cancel (b := (p edge).value t.before)
    simpa only [one_mul] using ht

end LeafTransition
end SubgroupProfile
end RamseyGroups
