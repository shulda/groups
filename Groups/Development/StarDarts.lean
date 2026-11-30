module

public import Groups.Development.PolygonDarts
public import Mathlib.Data.List.Perm.Subperm

@[expose] public section

namespace RamseyGroups.MultiplicationTables.ShellingIncidence

universe u v w

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X} {top : X} {path : List X}

/-- Reversing an oriented edge twice returns the original incidence. -/
@[simp] theorem edgeFlip_edgeFlip (D : T.ShellingIncidence top path) (d : D.Dart) :
    D.edgeFlip (D.edgeFlip d) = d := by
  apply Subtype.ext
  rw [edgeFlip_val, edgeFlip_val]
  exact DiagramDart.reverse_involutive d.val

/-- The oriented face boundary at one corner, starting toward the vertex. -/
noncomputable def cornerDarts (D : T.ShellingIncidence top path) (d : D.Dart) : List D.Dart :=
  [D.edgeFlip d, D.vertexRotation d, D.edgeFlip (D.linkDart d)]

theorem cornerDarts_realized {bottom : X} (D : T.ShellingIncidence top [bottom])
    (d : D.Dart) (hi : 2 ≤ d.val.source) :
    ∃ f ∈ D.faces, ((D.cornerDarts d).map Subtype.val).Perm f.darts := by
  classical
  obtain ⟨f, hf, hd⟩ := D.triangle_at_interior_corner d hi
  obtain ⟨hm, hn⟩ := D.own_faces_nodup hf
  let a := D.edgeFlip d
  let b := D.vertexRotation d
  let c := D.edgeFlip (D.linkDart d)
  have hc : c = D.faceSuccessor b := by simp [c, b, linkDart]
  have hb : b = D.faceSuccessor a := rfl
  have fstep {e : D.Dart} (he : e.val ∈ f.darts) :
      (D.faceSuccessor e).val ∈ f.darts :=
    (D.faceSuccessor_agrees hm e he).symm ▸ List.formPerm_apply_mem_of_mem he
  have ha_mem : a.val ∈ f.darts := hd
  have hb_mem : b.val ∈ f.darts := hb.symm ▸ fstep ha_mem
  have hc_mem : c.val ∈ f.darts := hc.symm ▸ fstep hb_mem
  have h₁ : a.val ≠ b.val := by
    intro he
    have := congrArg DiagramDart.source he
    rw [show a.val.source = d.val.target by exact D.edgeFlip_source d,
      show b.val.source = d.val.source by exact D.vertexRotation_preserves_source d] at this
    exact D.dart_source_ne_target d this.symm
  have h₂ : b.val ≠ c.val := by
    intro he
    have := congrArg DiagramDart.source he
    rw [show c.val.source = b.val.target by rw [hc, faceSuccessor_source]] at this
    exact D.dart_source_ne_target b this
  have h₃ : a.val ≠ c.val := by
    intro he
    have ht := congrArg DiagramDart.target he
    rw [show a.val.target = d.val.source by exact D.edgeFlip_target d,
      show c.val.target = d.val.target by exact (D.edgeFlip_target _).trans (D.linkDart_source d hi)] at ht
    exact D.dart_source_ne_target d ht
  have nodup : [a.val, b.val, c.val].Nodup := by simp [h₁, h₂, h₃]
  have hs : [a.val, b.val, c.val] ⊆ f.darts := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [ha_mem, hb_mem, hc_mem]
  obtain ⟨l, hl, hsub⟩ := List.subperm_iff.mp (nodup.subperm hs)
  have hlen : l.length = 3 := hl.length_eq.trans f.darts_length
  have heq : [a.val, b.val, c.val] = l := hsub.eq_of_length hlen.symm
  refine ⟨f, hf, ?_⟩
  change [a.val, b.val, c.val].Perm f.darts
  rw [heq]
  exact hl

/-- Rotating all the spokes just rotates the cyclic enumeration by one place. -/
theorem rotation_map_linkSpokes (D : T.ShellingIncidence top path) (d : D.Dart) :
    (D.linkSpokes d).map D.vertexRotation = (D.linkSpokes d).rotate 1 := by
  classical
  let l := D.linkSpokes d
  calc
    l.map D.vertexRotation = l.pmap l.next (fun _ h => h) := by
      rw [← List.pmap_eq_map (p := fun x => x ∈ l) (fun _ h => h)]
      apply List.pmap_congr_left
      intro a ha _ _
      exact (D.linkSpokes_next ha).symm
    _ = l.rotate 1 := List.pmap_next_eq_rotate_one l (D.linkSpokes_nodup d)

/-- The oriented darts of the star around a rotation orbit. -/
noncomputable def starDarts (D : T.ShellingIncidence top path) (d : D.Dart) : Multiset D.Dart :=
  (D.linkSpokes d).flatMap D.cornerDarts

/-- Interior spokes occur in both orientations in the star faces. Their other
darts are exactly the reversed sides of the link. -/
theorem starDarts_eq_link_add_spokes (D : T.ShellingIncidence top path) (d : D.Dart) :
    D.starDarts d = (D.linkSpokes d : Multiset D.Dart) +
      (D.linkSpokes d : Multiset D.Dart).map D.edgeFlip +
      (D.linkSpokes d : Multiset D.Dart).map (fun a => D.edgeFlip (D.linkDart a)) := by
  have hflat (l : List D.Dart) :
      ((l.flatMap D.cornerDarts : List D.Dart) : Multiset D.Dart) =
        (l : Multiset D.Dart).map D.vertexRotation +
        (l : Multiset D.Dart).map D.edgeFlip +
        (l : Multiset D.Dart).map (fun a => D.edgeFlip (D.linkDart a)) := by
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, ← Multiset.coe_add, ih, cornerDarts, ← Multiset.cons_coe,
        ← Multiset.singleton_add, Multiset.coe_nil, add_zero, Multiset.map_add,
        Multiset.map_singleton]
      abel
  have hrot := D.rotation_map_linkSpokes d
  have hm : (D.linkSpokes d : Multiset D.Dart).map D.vertexRotation = D.linkSpokes d := by
    simp only [Multiset.map_coe]
    rw [hrot]
    exact Multiset.coe_eq_coe.mpr ((D.linkSpokes d).rotate_perm 1)
  unfold starDarts
  rw [hflat, hm]

private theorem pathDarts_eq_map_dropLast {V : Type u} (next : V → V) (a b : V)
    (middle : List V) (h : (a :: (middle ++ [b])).IsChain (fun x y => next x = y)) :
    PolygonTriangulation.pathDarts a middle b =
      (((a :: (middle ++ [b])).dropLast.map (fun x => (x, next x))) : Multiset (V × V)) := by
  induction middle generalizing a with
  | nil =>
    have he := (List.isChain_cons_cons.mp h).1
    change next a = b at he
    simp [PolygonTriangulation.pathDarts, he]
  | cons c rest ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp (show
      (a :: c :: (rest ++ [b])).IsChain (fun x y => next x = y) from h)
    simp only [PolygonTriangulation.pathDarts, List.cons_append, List.dropLast_cons_cons,
      List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
    rw [ih c ht, he]

/-- Every oriented side of the replacement boundary is the corresponding
oriented side of the old link, indexed by its two successive spokes. -/
theorem replacement_boundary_eq_linkSpokes {bottom : X} (D : T.ShellingIncidence top [bottom])
    {d a b : D.Dart} {middle : List D.Dart}
    (he : D.linkSpokes d = a :: (middle ++ [b])) :
    PolygonTriangulation.pathDarts a middle b + {(b, a)} =
      (((D.linkSpokes d).map (fun x => (x, D.vertexRotation x))) : Multiset (D.Dart × D.Dart)) := by
  let l := a :: (middle ++ [b])
  have hl : l ≠ [] := List.cons_ne_nil _ _
  have hc : l.IsChain (fun x y => D.vertexRotation x = y) := by
    change (a :: (middle ++ [b])).IsChain _
    rw [← he]
    exact D.linkSpokes_rotation_chain d
  have hd : D.linkSpokes d ≠ [] := by rw [he]; exact hl
  have hlast : D.vertexRotation b = a := by
    simpa [he] using D.linkSpokes_rotation_close d hd
  rw [pathDarts_eq_map_dropLast D.vertexRotation a b middle hc]
  change (((l.dropLast.map (fun x => (x, D.vertexRotation x))) : List (D.Dart × D.Dart)) :
    Multiset (D.Dart × D.Dart)) + {(b, a)} = _
  have hs : l.dropLast ++ [b] = l := by
    have h := List.dropLast_append_getLast hl
    have hget : l.getLast hl = b := by simp [l]
    rwa [hget] at h
  have hm := congrArg (List.map (fun x => (x, D.vertexRotation x))) hs
  rw [List.map_append, List.map_singleton, hlast] at hm
  rw [he]
  change _ = (l.map (fun x => (x, D.vertexRotation x)) : Multiset (D.Dart × D.Dart))
  rw [← hm]
  rfl

theorem replacement_boundary_edge {bottom : X} (D : T.ShellingIncidence top [bottom])
    {d a b : D.Dart} {middle : List D.Dart}
    (he : D.linkSpokes d = a :: (middle ++ [b])) (hi : 2 ≤ d.val.source)
    {uv : D.Dart × D.Dart} (huv : uv ∈ PolygonTriangulation.pathDarts a middle b + {(b, a)}) :
    ∃ h : D.LinkShares uv.1 uv.2,
      (D.linkDart uv.1).val.source = uv.1.val.target ∧
      (D.linkDart uv.1).val.target = uv.2.val.target ∧
      T.dartLabel (D.linkDart uv.1).val = T.difference h := by
  rw [D.replacement_boundary_eq_linkSpokes he] at huv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp huv)
  have hix : 2 ≤ x.val.source := (D.linkSpokes_source hx) ▸ hi
  obtain ⟨shares, hlabel⟩ := D.linkDart_label x hix
  exact ⟨shares, D.linkDart_source x hix, D.linkDart_target x, hlabel⟩

/-- In the absence of parallel spokes, the link is a simple cycle on the
actual numbered vertices, even when some of their spoke labels coincide. -/
theorem linkTargets_nodup_of_no_parallel (D : T.ShellingIncidence top path) (d : D.Dart)
    (h : ∀ a b : D.Dart, a.val.source = d.val.source → b.val.source = d.val.source →
      a.val.target = b.val.target → a = b) :
    ((D.linkSpokes d).map (fun a => a.val.target)).Nodup :=
  List.Nodup.map_on (fun a ha b hb he =>
    h a b (D.linkSpokes_source ha) (D.linkSpokes_source hb) he) (D.linkSpokes_nodup d)

end RamseyGroups.MultiplicationTables.ShellingIncidence
