module

public import Groups.Development.ExcisedPolygon
public import Groups.Development.StarExcisionComplete

@[expose] public section

namespace RamseyGroups.MultiplicationTables

open Equiv.Perm PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}

namespace OpenPolygonMap

/-- A quadrilateral has a two-triangle filling when one diagonal supports
both adjacent triangle relations. -/
theorem finishSquare {B : Type z} [Fintype B] [DecidableEq B]
    {l : List B} (P : OpenPolygonMap T B l) {a b c d : B} (he : l = [a, b, c, d])
    (closing : X)
    (hfirst : T.ValidMul (P.label a) (P.label b) (T.inverseLabel closing))
    (hsecond : T.ValidMul (P.label c) (P.label d) closing)
    (hsep : ¬ (P.face * P.flip).SameCycle (P.flip b) (P.flip d)) :
    ∃ N : LabelledMap T (B ⊕ Bool), cycleCount N.face = cycleCount P.face + 1 := by
  subst l
  let Q : OpenPolygonMap T (B ⊕ Bool) [.inl c, .inl d, .inr true] :=
    P.cutEar (rest := [c]) closing hfirst hsep
  have hvalid : T.ValidMul (Q.label (.inl c)) (Q.label (.inl d))
      (T.inverseLabel (Q.label (.inr true))) := by
    change T.ValidMul (P.label c) (P.label d) (T.inverseLabel (T.inverseLabel closing))
    rwa [T.inverseLabel_inverseLabel]
  exact ⟨Q.finishTriangle hvalid, P.cutEar_cycleCount (rest := [c]) closing hfirst hsep⟩

end OpenPolygonMap

namespace LabelledMap

variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

/-- The inward side from the next spoke's target to the current target
carries their difference label in that order. -/
theorem inward_side_reverse_difference {B : Type z} [Fintype B] [DecidableEq B]
    {d s t : A} {removed : Finset A} (S : M.PartialStarExcision d removed B)
    (hd : M.Interior d) (hs : M.rotation.SameCycle d s) (hst : M.rotation s = t)
    (x : B) (hx : S.embed x = M.inwardSide s) :
    ∃ h : T.SharesTable (M.label t) (M.label s), M.label (S.embed x) = T.difference h := by
  obtain ⟨h, _⟩ := M.linkSide_label hd hs
  have heq := S.inwardSide_label hd hs hx h
  have h' : T.SharesTable (M.label t) (M.label s) := hst ▸ h.symm T
  refine ⟨h', heq.trans ?_⟩
  rw [← difference_symm h]
  simp only [hst]

/-- Choose a diagonal of a degree-four simple link and replace its star by
the two triangles along that diagonal. -/
theorem smaller_of_quadrilateral_link (hshort : ShortCyclesHaveChords T.SharesTable)
    (htri : T.TrianglesCovered) {d : A} (hd : M.Interior d) (hlen : (M.linkSpokes d).length = 4)
    (simple : ∀ a b, M.rotation.SameCycle d a → M.rotation.SameCycle d b →
      M.rotation.SameCycle (M.flip a) (M.flip b) → a = b) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
      cycleCount N.face + 2 = cycleCount M.face := by
  obtain ⟨a, b, c, e, he⟩ := List.length_eq_four.mp hlen
  obtain ⟨B, _, _, S, hcount⟩ := M.excise_star hd
  have hne : M.linkSpokes d ≠ [] := by simp [he]
  obtain ⟨side, hside, hspec⟩ := S.exists_polygon_boundary hd hne
  let P := S.openPolygon hd side hside hspec
  have ha : a ∈ M.linkSpokes d := by simp [he]
  have hb : b ∈ M.linkSpokes d := by simp [he]
  have hc : c ∈ M.linkSpokes d := by simp [he]
  have he' : e ∈ M.linkSpokes d := by simp [he]
  have hchain := M.linkSpokes_rotation_chain d
  rw [he] at hchain
  obtain ⟨hab, hchain⟩ := List.isChain_cons_cons.mp hchain
  obtain ⟨hbc, hchain⟩ := List.isChain_cons_cons.mp hchain
  obtain ⟨hce, _⟩ := List.isChain_cons_cons.mp hchain
  have hea : M.rotation e = a := by simpa [he] using M.linkSpokes_rotation_close d hne
  obtain ⟨ba, la⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle ha) hab _ (hside a ha)
  obtain ⟨cb, lb⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle hb) hbc _ (hside b hb)
  obtain ⟨ec, lc⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle hc) hce _ (hside c hc)
  obtain ⟨ae, le⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle he') hea _ (hside e he')
  change P.label (side a) = _ at la
  change P.label (side b) = _ at lb
  change P.label (side c) = _ at lc
  change P.label (side e) = _ at le
  have hnd : [a, b, c, e].Nodup := he ▸ M.linkSpokes_nodup d
  have hnca : c ≠ a := fun h => (List.nodup_cons.mp hnd).1 (by simp [← h])
  have hnbe : b ≠ e := fun h => (List.nodup_cons.mp hnd.of_cons).1 (by simp [h])
  have sep (s t : A) (hs : s ∈ M.linkSpokes d) (ht : t ∈ M.linkSpokes d) (hne : s ≠ t) :
      ¬ (P.face * P.flip).SameCycle (P.flip (side s)) (P.flip (side t)) :=
    S.inwardSide_targets_distinct hd simple (M.linkSpokes_cycle hs) (M.linkSpokes_cycle ht)
      hne (hside s hs) (hside t ht)
  have commit (h : ∃ N : LabelledMap T (B ⊕ Bool), cycleCount N.face = cycleCount P.face + 1) :
      ∃ (C : Type z) (_ : Fintype C) (_ : DecidableEq C) (N : LabelledMap T C),
        cycleCount N.face + 2 = cycleCount M.face := by
    obtain ⟨N, hN⟩ := h
    refine ⟨_, inferInstance, inferInstance, N, ?_⟩
    change cycleCount N.face = cycleCount S.face + 1 at hN
    omega
  apply commit
  rcases hshort.square_diagonal T.sharesTable_refl (fun {_ _} h => h.symm T)
      (ba.symm T) (cb.symm T) (ec.symm T) (ae.symm T) with ac | be
  · have hbnd : (M.linkSpokes d).reverse.map side = [side e, side c, side b, side a] := by simp [he]
    refine P.finishSquare hbnd (T.difference (ac.symm T)) ?_ ?_ (sep c a hc ha hnca)
    · rw [le, lc, difference_symm ac, T.inverseLabel_inverseLabel]
      exact T.difference_triangle htri ae ec ac
    · rw [lb, la]
      exact T.difference_triangle htri cb ba (ac.symm T)
  · let Q := P.rotate 1
    have hbnd : ((M.linkSpokes d).reverse.map side).rotate 1 = [side c, side b, side a, side e] := by
      rw [he]
      rfl
    apply Q.finishSquare hbnd (T.difference be) _ _ (sep b e hb he' hnbe)
    · change T.ValidMul (P.label (side c)) (P.label (side b)) (T.inverseLabel (T.difference be))
      rw [lc, lb, ← difference_symm be]
      exact T.difference_triangle htri ec cb (be.symm T)
    · change T.ValidMul (P.label (side a)) (P.label (side e)) (T.difference be)
      rw [la, le]
      exact T.difference_triangle htri ba ae be

end LabelledMap

end RamseyGroups.MultiplicationTables
