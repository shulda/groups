module

public import Groups.Development.StarReplacementSquare

@[expose] public section

namespace RamseyGroups.MultiplicationTables

open DartMap Equiv.Perm PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}

namespace OpenPolygonMap

/-- Fill a pentagon by two cuts sharing the initial vertex of the boundary. -/
theorem finishPentagon {B : Type z} [Fintype B] [DecidableEq B]
    {l : List B} (P : OpenPolygonMap T B l) {a b c d e : B} (he : l = [a, b, c, d, e])
    (first second : X)
    (hfirst : T.ValidMul (P.label a) (P.label b) (T.inverseLabel first))
    (hsecond : T.ValidMul (T.inverseLabel first) (P.label c) (T.inverseLabel second))
    (hlast : T.ValidMul (P.label d) (P.label e) second)
    (hsep₁ : ¬ (P.face * P.flip).SameCycle (P.flip b) (P.flip e))
    (hsep₂ : ¬ (P.face * P.flip).SameCycle (P.flip c) (P.flip e)) :
    ∃ N : LabelledMap T ((B ⊕ Bool) ⊕ Bool), cycleCount N.face = cycleCount P.face + 2 := by
  subst l
  let Q : OpenPolygonMap T (B ⊕ Bool) [.inl c, .inl d, .inl e, .inr true] :=
    P.cutEar (rest := [c, d]) first hfirst hsep₁
  let R := Q.rotate 3
  have hbe : b ≠ e := by
    intro h
    exact hsep₁ ((congrArg P.flip h).sameCycle _)
  have hsep : ¬ (R.face * R.flip).SameCycle (R.flip (.inl c)) (R.flip (.inl e)) := by
    change ¬ (diagonalFace P.face b e * diagonalFlip P.flip).SameCycle
      (.inl (P.flip c)) (.inl (P.flip e))
    rw [diagonalRotation_sameCycle_old P.flip P.face hbe P.flip_involutive]
    exact hsep₂
  obtain ⟨N, hN⟩ := R.finishSquare (show _ = [.inr true, .inl c, .inl d, .inl e] by rfl)
    second hsecond hlast hsep
  have hQ : cycleCount Q.face = cycleCount P.face + 1 :=
    P.cutEar_cycleCount (rest := [c, d]) first hfirst hsep₁
  change cycleCount N.face = cycleCount Q.face + 1 at hN
  exact ⟨N, by omega⟩

/-- A fan of two diagonals gives a pentagon filling when its sides are
differences between consecutive vertex labels. -/
theorem finishPentagonFan {B : Type z} [Fintype B] [DecidableEq B]
    {l : List B} (P : OpenPolygonMap T B l) {a b c d e : B} (he : l = [a, b, c, d, e])
    (htri : T.TrianglesCovered) {p q r s t : X}
    (pq : T.SharesTable p q) (qr : T.SharesTable q r) (rs : T.SharesTable r s)
    (st : T.SharesTable s t) (tp : T.SharesTable t p)
    (pr : T.SharesTable p r) (ps : T.SharesTable p s)
    (ha : P.label a = T.difference pq) (hb : P.label b = T.difference qr)
    (hc : P.label c = T.difference rs) (hd : P.label d = T.difference st)
    (he' : P.label e = T.difference tp)
    (hsep₁ : ¬ (P.face * P.flip).SameCycle (P.flip b) (P.flip e))
    (hsep₂ : ¬ (P.face * P.flip).SameCycle (P.flip c) (P.flip e)) :
    ∃ N : LabelledMap T ((B ⊕ Bool) ⊕ Bool), cycleCount N.face = cycleCount P.face + 2 := by
  refine P.finishPentagon he (T.difference (pr.symm T)) (T.difference (ps.symm T)) ?_ ?_ ?_ hsep₁ hsep₂
  · rw [ha, hb, difference_symm pr, T.inverseLabel_inverseLabel]
    exact T.difference_triangle htri pq qr pr
  · rw [hc, difference_symm pr, difference_symm ps, T.inverseLabel_inverseLabel,
      T.inverseLabel_inverseLabel]
    exact T.difference_triangle htri pr rs ps
  · rw [hd, he']
    exact T.difference_triangle htri st tp (ps.symm T)

end OpenPolygonMap

namespace LabelledMap

variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

/-- Replace a degree-five simple star by the three triangles of an allowed fan. -/
theorem smaller_of_pentagonal_link (hshort : ShortCyclesHaveChords T.SharesTable)
    (htri : T.TrianglesCovered) {d : A} (hd : M.Interior d) (hlen : (M.linkSpokes d).length = 5)
    (simple : ∀ a b, M.rotation.SameCycle d a → M.rotation.SameCycle d b →
      M.rotation.SameCycle (M.flip a) (M.flip b) → a = b) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B) (N : LabelledMap T B),
      cycleCount N.face + 2 = cycleCount M.face := by
  obtain ⟨a, tail, htail, hfour⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b, c, e, f, hfive⟩ := List.length_eq_four.mp hfour
  have he : M.linkSpokes d = [a, b, c, e, f] := by rw [← htail, hfive]
  obtain ⟨B, _, _, S, hcount⟩ := M.excise_star hd
  have hne : M.linkSpokes d ≠ [] := by simp [he]
  obtain ⟨side, hside, hspec⟩ := S.exists_polygon_boundary hd hne
  let P := S.openPolygon hd side hside hspec
  have ha : a ∈ M.linkSpokes d := by simp [he]
  have hb : b ∈ M.linkSpokes d := by simp [he]
  have hc : c ∈ M.linkSpokes d := by simp [he]
  have he' : e ∈ M.linkSpokes d := by simp [he]
  have hf : f ∈ M.linkSpokes d := by simp [he]
  have hchain := M.linkSpokes_rotation_chain d
  rw [he] at hchain
  obtain ⟨hab, hchain⟩ := List.isChain_cons_cons.mp hchain
  obtain ⟨hbc, hchain⟩ := List.isChain_cons_cons.mp hchain
  obtain ⟨hce, hchain⟩ := List.isChain_cons_cons.mp hchain
  obtain ⟨hef, _⟩ := List.isChain_cons_cons.mp hchain
  have hfa : M.rotation f = a := by simpa [he] using M.linkSpokes_rotation_close d hne
  obtain ⟨ba, la⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle ha) hab _ (hside a ha)
  obtain ⟨cb, lb⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle hb) hbc _ (hside b hb)
  obtain ⟨ec, lc⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle hc) hce _ (hside c hc)
  obtain ⟨fe, le⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle he') hef _ (hside e he')
  obtain ⟨af, lf⟩ := M.inward_side_reverse_difference S hd (M.linkSpokes_cycle hf) hfa _ (hside f hf)
  change P.label (side a) = _ at la
  change P.label (side b) = _ at lb
  change P.label (side c) = _ at lc
  change P.label (side e) = _ at le
  change P.label (side f) = _ at lf
  have hnd : [a, b, c, e, f].Nodup := he ▸ M.linkSpokes_nodup d
  have sep (s t : A) (hs : s ∈ M.linkSpokes d) (ht : t ∈ M.linkSpokes d) (hne : s ≠ t) :
      ¬ (P.face * P.flip).SameCycle (P.flip (side s)) (P.flip (side t)) :=
    S.inwardSide_targets_distinct hd simple (M.linkSpokes_cycle hs) (M.linkSpokes_cycle ht)
      hne (hside s hs) (hside t ht)
  have distinct : a ≠ c ∧ a ≠ e ∧ b ≠ e ∧ b ≠ f ∧ c ≠ f := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil] at hnd
    exact ⟨hnd.1.2.1, hnd.1.2.2.1, hnd.2.1.2.1, hnd.2.1.2.2,
      hnd.2.2.1.2⟩
  obtain ⟨nac, nae, nbe, nbf, ncf⟩ := distinct
  have commit (h : ∃ N : LabelledMap T ((B ⊕ Bool) ⊕ Bool),
      cycleCount N.face = cycleCount P.face + 2) :
      ∃ (C : Type z) (_ : Fintype C) (_ : DecidableEq C) (N : LabelledMap T C),
        cycleCount N.face + 2 = cycleCount M.face := by
    obtain ⟨N, hN⟩ := h
    refine ⟨_, inferInstance, inferInstance, N, ?_⟩
    change cycleCount N.face = cycleCount S.face + 2 at hN
    omega
  apply commit
  have hbnd : (M.linkSpokes d).reverse.map side = [side f, side e, side c, side b, side a] := by simp [he]
  rcases hshort.pentagon_fan T.sharesTable_refl (fun {_ _} h => h.symm T)
      (ba.symm T) (cb.symm T) (ec.symm T) (fe.symm T) (af.symm T) with
      ⟨ac, ae⟩ | ⟨be, bf⟩ | ⟨cf, ca⟩ | ⟨ea, eb⟩ | ⟨fb, fc⟩
  · exact P.finishPentagonFan hbnd htri af fe ec cb ba ae ac lf le lc lb la
      (sep e a he' ha nae.symm) (sep c a hc ha nac.symm)
  · let Q := P.rotate 4
    have hbnd' : ((M.linkSpokes d).reverse.map side).rotate 4 =
        [side a, side f, side e, side c, side b] := by rw [hbnd]; rfl
    exact Q.finishPentagonFan hbnd' htri ba af fe ec cb bf be la lf le lc lb
      (sep f b hf hb nbf.symm) (sep e b he' hb nbe.symm)
  · let Q := P.rotate 3
    have hbnd' : ((M.linkSpokes d).reverse.map side).rotate 3 =
        [side b, side a, side f, side e, side c] := by rw [hbnd]; rfl
    exact Q.finishPentagonFan hbnd' htri cb ba af fe ec ca cf lb la lf le lc
      (sep a c ha hc nac) (sep f c hf hc ncf.symm)
  · let Q := P.rotate 2
    have hbnd' : ((M.linkSpokes d).reverse.map side).rotate 2 =
        [side c, side b, side a, side f, side e] := by rw [hbnd]; rfl
    exact Q.finishPentagonFan hbnd' htri ec cb ba af fe eb ea lc lb la lf le
      (sep b e hb he' nbe) (sep a e ha he' nae)
  · let Q := P.rotate 1
    have hbnd' : ((M.linkSpokes d).reverse.map side).rotate 1 =
        [side e, side c, side b, side a, side f] := by rw [hbnd]; rfl
    exact Q.finishPentagonFan hbnd' htri fe ec cb ba af fc fb le lc lb la lf
      (sep c f hc hf ncf) (sep b f hb hf nbf)

end LabelledMap

end RamseyGroups.MultiplicationTables
