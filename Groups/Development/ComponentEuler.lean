module

public import Groups.Development.DartSwitch

@[expose] public section

namespace RamseyGroups.DartMap

open PermutationEuler Relation

variable {A : Type*}

private theorem componentInvariant {flip face : Equiv.Perm A} (c : A)
    {x y : A} (hxy : Reaches flip face x y) :
    Reaches flip face c y ↔ Reaches flip face c x :=
  ⟨fun h => .trans _ _ _ h (.symm _ _ hxy), fun h => .trans _ _ _ h hxy⟩

variable [Fintype A] [DecidableEq A]

/-- The permutation of the faces is unchanged on each side of a cut, so
the face counts of the two components add to the original face count. -/
theorem componentFace_count (flip face : Equiv.Perm A) (a b : A)
    (hcover : ∀ x, Reaches flip face a x ∨ Reaches flip face b x)
    (hsep : ¬ Reaches flip face a b) :
    letI : Fintype (Component flip face a) := Fintype.ofFinite _
    letI : Fintype (Component flip face b) := Fintype.ofFinite _
    cycleCount face = cycleCount (componentFace flip face a) +
      cycleCount (componentFace flip face b) := by
  let s : Set A := {x | Reaches flip face a x}
  let t : Set A := {x | Reaches flip face b x}
  let : Fintype s := Fintype.ofFinite (Component flip face a)
  let : Fintype t := Fintype.ofFinite (Component flip face b)
  exact cycleCount_restrict_partition face s t
    (fun x => componentInvariant a (reaches_face flip face x))
    (fun x => componentInvariant b (reaches_face flip face x))
    (fun _ hx hy => hsep (.trans _ _ _ hx (.symm _ _ hy))) hcover

/-- In a dart map with two components, equality in the summed Euler bound
forces equality in both components. -/
theorem two_components_euler (flip face : Equiv.Perm A) (a b : A)
    (hcover : ∀ x, Reaches flip face a x ∨ Reaches flip face b x)
    (hsep : ¬ Reaches flip face a b)
    (he : cycleCount face + cycleCount flip + cycleCount (face * flip) = Fintype.card A + 4) :
    letI : Fintype (Component flip face a) := Fintype.ofFinite _
    letI : Fintype (Component flip face b) := Fintype.ofFinite _
    cycleCount (componentFace flip face a) + cycleCount (componentFlip flip face a) +
        cycleCount (componentFace flip face a * componentFlip flip face a) =
        Fintype.card (Component flip face a) + 2 ∧
      cycleCount (componentFace flip face b) + cycleCount (componentFlip flip face b) +
        cycleCount (componentFace flip face b * componentFlip flip face b) =
        Fintype.card (Component flip face b) + 2 := by
  let s : Set A := {x | Reaches flip face a x}
  let t : Set A := {x | Reaches flip face b x}
  let fa : Fintype (Component flip face a) := Fintype.ofFinite _
  let fb : Fintype (Component flip face b) := Fintype.ofFinite _
  let : Fintype (Component flip face a) := fa
  let : Fintype (Component flip face b) := fb
  let : Fintype s := fa
  let : Fintype t := fb
  have disj (x : A) (hs : x ∈ s) (ht : x ∈ t) : False :=
    hsep (.trans _ _ _ hs (.symm _ _ ht))
  have hcard : Fintype.card s + Fintype.card t = Fintype.card A := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (componentsEquivOfCover hcover hsep)
  have hflip (c x : A) := componentInvariant c (reaches_flip flip face x)
  have hface (c x : A) := componentInvariant c (reaches_face flip face x)
  have hrot (c x : A) : Reaches flip face c ((face * flip) x) ↔ Reaches flip face c x :=
    (hface c (flip x)).trans (hflip c x)
  have flipCount : cycleCount flip = cycleCount (componentFlip flip face a) +
      cycleCount (componentFlip flip face b) :=
    cycleCount_restrict_partition flip s t (hflip a) (hflip b) disj hcover
  have faceCount := componentFace_count flip face a b hcover hsep
  have hr (c : A) : (face * flip).subtypePerm (hrot c) =
      componentFace flip face c * componentFlip flip face c := by
    ext x
    rfl
  have rotCount : cycleCount (face * flip) =
      cycleCount (componentFace flip face a * componentFlip flip face a) +
      cycleCount (componentFace flip face b * componentFlip flip face b) := by
    simpa only [hr] using cycleCount_restrict_partition (face * flip) s t
      (hrot a) (hrot b) disj hcover
  have conn (c : A) (x y : Component flip face c) :
      Reaches (componentFace flip face c) (componentFlip flip face c) x y :=
    EqvGen.mono (fun _ _ h => Or.symm h) x y (component_connected flip face c x y)
  have ha := cycleCount_euler _ _ (conn a)
  have hb := cycleCount_euler _ _ (conn b)
  change Fintype.card (Component flip face a) + Fintype.card (Component flip face b) =
    Fintype.card A at hcard
  rw [faceCount, flipCount, rotCount, ← hcard] at he
  exact ⟨by omega, by omega⟩

/-- Re-pairing a parallel pair in a spherical map yields two spherical
components. Their darts are partitioned by reachability from the cut. -/
theorem switch_cut_euler {flip face : Equiv.Perm A} {a b : A}
    (hinv : Function.Involutive flip) (hfixed : ∀ x, flip x ≠ x)
    (hne : a ≠ b) (hsecond : flip a ≠ b)
    (hconn : ∀ x y, Reaches flip face x y)
    (he : cycleCount face + cycleCount flip + cycleCount (face * flip) = Fintype.card A + 2)
    (hs : (face * flip).SameCycle a b)
    (ht : (face * flip).SameCycle (flip a) (flip b))
    (hends : ¬ (face * flip).SameCycle a (flip a)) :
    let cut := switchFlip flip a b
    letI : Fintype (Component cut face a) := Fintype.ofFinite _
    letI : Fintype (Component cut face b) := Fintype.ofFinite _
    (∀ x, Reaches cut face a x ∨ Reaches cut face b x) ∧
      ¬ Reaches cut face a b ∧
      (cycleCount (componentFace cut face a) + cycleCount (componentFlip cut face a) +
        cycleCount (componentFace cut face a * componentFlip cut face a) =
        Fintype.card (Component cut face a) + 2) ∧
      cycleCount (componentFace cut face b) + cycleCount (componentFlip cut face b) +
        cycleCount (componentFace cut face b * componentFlip cut face b) =
        Fintype.card (Component cut face b) + 2 := by
  have hcover := reaches_switchFlip hinv hfixed hsecond hconn
  have hr := cycleCount_rotation_switch hinv hne hs ht hends
  have hsep := switch_separates_of_rotation_count hinv hfixed hsecond hconn he hr
  have hf : cycleCount (switchFlip flip a b) = cycleCount flip := by
    unfold cycleCount
    have hc : (switchFlip flip a b).cycleType = flip.cycleType :=
      Equiv.Perm.cycleType_conj (σ := flip) (τ := Equiv.swap a b)
    rw [hc]
  have htotal : cycleCount face + cycleCount (switchFlip flip a b) +
      cycleCount (face * switchFlip flip a b) = Fintype.card A + 4 := by
    rw [hf, hr, ← Nat.add_assoc, he]
  exact ⟨hcover, hsep, two_components_euler _ _ _ _ hcover hsep htotal⟩

end RamseyGroups.DartMap
