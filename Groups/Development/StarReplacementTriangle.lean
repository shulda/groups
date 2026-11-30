module

public import Groups.Development.ExcisedPolygon
public import Groups.Development.StarExcisionComplete

@[expose] public section

namespace RamseyGroups.MultiplicationTables.LabelledMap

open Equiv.Perm PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}
variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

private theorem finish_triangular_polygon {B : Type z} [Fintype B] [DecidableEq B]
    {l : List B} (P : OpenPolygonMap T B l) {a b c : B} (he : l = [a, b, c])
    (hvalid : T.ValidMul (P.label a) (P.label b) (T.inverseLabel (P.label c))) :
    ∃ N : LabelledMap T B, N.face = P.face := by
  subst l
  exact ⟨P.finishTriangle hvalid, rfl⟩

/-- The three inward sides of the excised face give a valid product, in
reverse order to the spokes. -/
theorem inward_triangle_labels (htri : T.TrianglesCovered) {d a b c : A}
    (hd : M.Interior d) (he : M.linkSpokes d = [a, b, c]) :
    T.ValidMul (M.label (M.inwardSide c)) (M.label (M.inwardSide b))
      (T.inverseLabel (M.label (M.inwardSide a))) := by
  have ha := M.linkSpokes_cycle (show a ∈ M.linkSpokes d by simp [he])
  have hb := M.linkSpokes_cycle (show b ∈ M.linkSpokes d by simp [he])
  have hc := M.linkSpokes_cycle (show c ∈ M.linkSpokes d by simp [he])
  have hchain := M.linkSpokes_rotation_chain d
  rw [he] at hchain
  have hab : M.rotation a = b := (List.isChain_cons_cons.mp hchain).1
  have hbc : M.rotation b = c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
  have hne : M.linkSpokes d ≠ [] := by simp [he]
  have hca : M.rotation c = a := by simpa [he] using M.linkSpokes_rotation_close d hne
  obtain ⟨sab, lab⟩ := M.linkSide_label hd ha
  obtain ⟨sbc, lbc⟩ := M.linkSide_label hd hb
  obtain ⟨sca, lca⟩ := M.linkSide_label hd hc
  have sab' : T.SharesTable (M.label a) (M.label b) := hab ▸ sab
  have sbc' : T.SharesTable (M.label b) (M.label c) := hbc ▸ sbc
  have sca' : T.SharesTable (M.label c) (M.label a) := hca ▸ sca
  have lab' : M.label (M.linkSide a) = T.difference sab' := by simpa only [hab] using lab
  have lbc' : M.label (M.linkSide b) = T.difference sbc' := by simpa only [hbc] using lbc
  have lca' : M.label (M.linkSide c) = T.difference sca' := by simpa only [hca] using lca
  have hvalid : T.ValidMul (T.difference sab') (T.difference sbc')
      (T.inverseLabel (T.difference sca')) := by
    rw [← difference_symm sca']
    exact T.difference_triangle htri sab' sbc' (sca'.symm T)
  rw [inwardSide, inwardSide, inwardSide, M.flip_label, M.flip_label, M.flip_label,
    lab', lbc', lca', T.inverseLabel_inverseLabel]
  exact hvalid.rotate_face.reverse_face

/-- A degree-three interior star can be replaced by its triangular link,
with exactly two fewer faces. -/
theorem smaller_of_triangular_link (htri : T.TrianglesCovered) {d : A}
    (hd : M.Interior d) (hlen : (M.linkSpokes d).length = 3) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
      cycleCount N.face + 2 = cycleCount M.face := by
  obtain ⟨a, b, c, he⟩ := List.length_eq_three.mp hlen
  obtain ⟨B, _, _, S, hcount⟩ := M.excise_star hd
  have hne : M.linkSpokes d ≠ [] := by simp [he]
  obtain ⟨side, hside, hspec⟩ := S.exists_polygon_boundary hd hne
  let P := S.openPolygon hd side hside hspec
  have hbnd : (M.linkSpokes d).reverse.map side = [side c, side b, side a] := by simp [he]
  have ha : a ∈ M.linkSpokes d := by simp [he]
  have hb : b ∈ M.linkSpokes d := by simp [he]
  have hc : c ∈ M.linkSpokes d := by simp [he]
  have hvalid : T.ValidMul (P.label (side c)) (P.label (side b))
      (T.inverseLabel (P.label (side a))) := by
    change T.ValidMul (M.label (S.embed (side c))) (M.label (S.embed (side b)))
      (T.inverseLabel (M.label (S.embed (side a))))
    rw [hside _ ha, hside _ hb, hside _ hc]
    exact M.inward_triangle_labels htri hd he
  obtain ⟨N, hN⟩ := finish_triangular_polygon P hbnd hvalid
  refine ⟨B, inferInstance, inferInstance, N, ?_⟩
  change N.face = S.face at hN
  rw [hN]
  omega

end RamseyGroups.MultiplicationTables.LabelledMap
