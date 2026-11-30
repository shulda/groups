module

public import Groups.Development.DartSwitch
public import Groups.Development.Connectedness
public import Groups.Development.OrbitCounts

@[expose] public section

namespace RamseyGroups.MultiplicationTables.ShellingIncidence

open DartMap PermutationEuler

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : RamseyGroups.MultiplicationTables ι G X} {top : X} {path : List X}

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
  classical
  letI : DecidableEq D.Dart := Classical.decEq D.Dart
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
  exact switchComponentsEquiv hw D.edgeFlip_ne hfn hc
    (switch_separates hw D.edgeFlip_ne hanb hfn hc hχ ((same _ _).mpr hs) htarget hends)

end RamseyGroups.MultiplicationTables.ShellingIncidence
