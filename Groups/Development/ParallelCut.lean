module

public import Groups.Development.ComponentEuler
public import Groups.Development.Connectedness
public import Groups.Development.OrbitCounts

@[expose] public section

namespace RamseyGroups.MultiplicationTables.ShellingIncidence

open DartMap PermutationEuler

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : RamseyGroups.MultiplicationTables ι G X} {top : X} {path : List X}

/-- Both sides of a parallel cut in a realized spherical map satisfy Euler
equality with the restricted edge and face permutations. -/
theorem parallelCut_spherical (D : T.ShellingIncidence top path)
    (hEuler : D.vertexCount + D.faces.length = D.edges.length + 1)
    (a b : D.Dart) (hab : a.val.edge ≠ b.val.edge)
    (hs : a.val.source = b.val.source) (ht : a.val.target = b.val.target)
    (hne : a.val.source ≠ a.val.target) :
    letI := Classical.decEq D.Dart
    let cut := switchFlip D.edgeFlip a b
    letI : Fintype (Component cut D.faceSuccessor a) := Fintype.ofFinite _
    letI : Fintype (Component cut D.faceSuccessor b) := Fintype.ofFinite _
    (∀ x, Reaches cut D.faceSuccessor a x ∨ Reaches cut D.faceSuccessor b x) ∧
      ¬ Reaches cut D.faceSuccessor a b ∧
      (cycleCount (componentFace cut D.faceSuccessor a) +
        cycleCount (componentFlip cut D.faceSuccessor a) +
        cycleCount (componentFace cut D.faceSuccessor a * componentFlip cut D.faceSuccessor a) =
        Fintype.card (Component cut D.faceSuccessor a) + 2) ∧
      cycleCount (componentFace cut D.faceSuccessor b) +
        cycleCount (componentFlip cut D.faceSuccessor b) +
        cycleCount (componentFace cut D.faceSuccessor b * componentFlip cut D.faceSuccessor b) =
        Fintype.card (Component cut D.faceSuccessor b) + 2 := by
  classical
  let : DecidableEq D.Dart := Classical.decEq D.Dart
  have hw : Function.Involutive D.edgeFlip := fun x =>
    Subtype.ext (DiagramDart.reverse_involutive x.val)
  have hanb : a ≠ b := fun he => hab (congrArg (fun x : D.Dart => x.val.edge) he)
  have hfn : D.edgeFlip a ≠ b := fun he => hab (by
    rw [← he, edgeFlip_val, DiagramDart.edge_reverse])
  have same (x y : D.Dart) : D.vertexRotation.SameCycle x y ↔ x.val.source = y.val.source :=
    D.rotation_cycle_eq_source hEuler x y
  have hv : cycleCount D.vertexRotation = D.vertexCount := by
    rw [cycleCount_eq_card_orbits]
    have hi : Function.Injective D.rotationSource := by
      intro x y he
      refine Quotient.inductionOn₂ x y (fun x y he => ?_) he
      exact Quotient.sound ((same x y).mpr (congrArg Fin.val he))
    rw [Nat.card_congr (Equiv.ofBijective D.rotationSource ⟨hi, D.rotationSource_onto⟩),
      Nat.card_fin]
  have hχ : cycleCount D.faceSuccessor + cycleCount D.edgeFlip +
      cycleCount (D.faceSuccessor * D.edgeFlip) = Fintype.card D.Dart + 2 := by
    rw [show D.faceSuccessor * D.edgeFlip = D.vertexRotation from rfl,
      hv, D.cycleCount_faceSuccessor, D.cycleCount_edgeFlip, D.card_dart]
    omega
  have hc : ∀ x y, Reaches D.edgeFlip D.faceSuccessor x y := by
    intro x y
    exact Relation.EqvGen.mono (r := D.DartStep) (fun _ _ h => Or.symm h) x y
      (D.darts_connected x y)
  have hends : ¬ D.vertexRotation.SameCycle a (D.edgeFlip a) := by
    intro hh
    exact hne ((same _ _).mp hh |>.trans (D.edgeFlip_source a))
  have htarget : D.vertexRotation.SameCycle (D.edgeFlip a) (D.edgeFlip b) := by
    apply (same _ _).mpr
    simpa only [D.edgeFlip_source] using ht
  exact switch_cut_euler hw D.edgeFlip_ne hanb hfn hc hχ ((same _ _).mpr hs) htarget hends

/-- In a realized spherical map a parallel pair gives a cut with exactly
two components, without changing the permutation of the faces. -/
noncomputable def parallelCut (D : T.ShellingIncidence top path)
    (hEuler : D.vertexCount + D.faces.length = D.edges.length + 1)
    (a b : D.Dart) (hab : a.val.edge ≠ b.val.edge)
    (hs : a.val.source = b.val.source) (ht : a.val.target = b.val.target)
    (hne : a.val.source ≠ a.val.target) :
    letI := Classical.decEq D.Dart
    Component (switchFlip D.edgeFlip a b) D.faceSuccessor a ⊕
      Component (switchFlip D.edgeFlip a b) D.faceSuccessor b ≃ D.Dart := by
  have h := D.parallelCut_spherical hEuler a b hab hs ht hne
  exact componentsEquivOfCover h.1 h.2.1

end RamseyGroups.MultiplicationTables.ShellingIncidence
