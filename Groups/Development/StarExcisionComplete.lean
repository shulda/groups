module

public import Groups.Development.StarExcision

@[expose] public section

namespace RamseyGroups.MultiplicationTables.LabelledMap

open Equiv.Perm DartMap PermutationEuler

universe u v w z

variable {ι : Type v} {G : ι → Type w} [∀ i, Group (G i)] {X : Type u}
variable {T : MultiplicationTables ι G X}
variable {A : Type z} [Fintype A] [DecidableEq A] (M : LabelledMap T A)

private theorem cycleCount_cast_removed {d : A} {B : Type z} [Fintype B] [DecidableEq B]
    {r s : Finset A} (h : r = s) (N : M.PartialStarExcision d r B) :
    cycleCount (h ▸ N : M.PartialStarExcision d s B).face = cycleCount N.face := by
  subst s
  rfl

private theorem excise_remaining {d anchor : A} (hd : M.Interior d) (todo done : List A)
    (he : M.linkSpokes d = done ++ (todo ++ [anchor]))
    {B : Type z} [Fintype B] [DecidableEq B] (S : M.PartialStarExcision d done.toFinset B)
    (hcount : cycleCount S.face + done.length = cycleCount M.face) :
    ∃ (C : Type z) (_ : Fintype C) (_ : DecidableEq C)
      (N : M.PartialStarExcision d (M.linkSpokes d).toFinset C),
      cycleCount N.face + (M.linkSpokes d).length = cycleCount M.face + 1 := by
  induction todo generalizing done B with
  | nil =>
    have he' : M.linkSpokes d = done ++ [anchor] := he
    have hnd := M.linkSpokes_nodup d
    rw [he'] at hnd
    have han : anchor ∉ done.toFinset := by
      simpa only [List.mem_toFinset] using fun ha => hnd.disjoint ha (List.mem_singleton_self anchor)
    have hac : M.rotation.SameCycle d anchor := M.linkSpokes_cycle (he'.symm ▸ by simp)
    obtain ⟨a, ha⟩ := S.spoke_survives hac han
    have har : M.rotation.SameCycle d (S.embed a) := ha.symm ▸ hac
    have hleaf := S.leaf_case a har (fun x hx => by
      apply S.embed.injective
      rw [ha]
      have hm := M.mem_linkSpokes_of_cycle hd hx
      rw [he', List.mem_append] at hm
      rcases hm with hm | hm
      · exact (((S.survives _).1 ⟨x, rfl⟩).1 (List.mem_toFinset.mpr hm)).elim
      · simpa only [List.mem_singleton] using hm)
    let N := S.erase hd a har (Or.inr hleaf)
    have hc : cycleCount N.face = cycleCount S.face := S.erase_leaf_count hd a har hleaf
    have hset : insert (S.embed a) done.toFinset = (M.linkSpokes d).toFinset := by
      rw [ha, he', List.toFinset_append]
      ext x
      simp
    refine ⟨_, inferInstance, inferInstance, hset ▸ N, ?_⟩
    have htransport := cycleCount_cast_removed M hset N
    rw [htransport, hc, he', List.length_append, List.length_singleton]
    omega
  | cons a rest ih =>
    let left := rest ++ [anchor]
    have hleft : left ≠ [] := by simp [left]
    let c := left.head hleft
    have hcm : c ∈ left := List.head_mem hleft
    have he' : M.linkSpokes d = done ++ a :: left := he
    have hnd := M.linkSpokes_nodup d
    rw [he'] at hnd
    have hchain := M.linkSpokes_rotation_chain d
    rw [he'] at hchain
    have hnext : M.rotation a = c := by
      apply ((List.isChain_append.mp hchain).2.1).rel_head?
      rw [List.head?_eq_some_head hleft]
      rfl
    have han : a ∉ done.toFinset := by
      simpa only [List.mem_toFinset] using fun ha => hnd.disjoint ha List.mem_cons_self
    have hcn : c ∉ done.toFinset := by
      simpa only [List.mem_toFinset] using fun hc => hnd.disjoint hc (List.mem_cons_of_mem _ hcm)
    have hac : M.rotation.SameCycle d a := M.linkSpokes_cycle (he'.symm ▸ by simp)
    obtain ⟨x, hx⟩ := S.spoke_survives hac han
    have hcc : M.rotation.SameCycle d c := hnext ▸ sameCycle_apply_right.mpr hac
    obtain ⟨y, hy⟩ := S.spoke_survives hcc hcn
    have hax : M.rotation.SameCycle d (S.embed x) := hx.symm ▸ hac
    obtain ⟨hm, hf⟩ := S.merge_case hd x y hax (by rw [hx, hy, hnext])
    let N := S.erase hd x hax (Or.inl ⟨hm, hf⟩)
    have hnc : cycleCount N.face + 1 = cycleCount S.face := S.erase_merge_count hd x hax hm hf
    have hset : insert (S.embed x) done.toFinset = (done ++ [a]).toFinset := by
      rw [hx, List.toFinset_append]
      ext x
      simp
    have htransport := cycleCount_cast_removed M hset N
    apply ih (done ++ [a]) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using he) (hset ▸ N)
    rw [htransport, List.length_append, List.length_singleton]
    omega

/-- Remove the spokes of an interior star. The reversed sides become a single
cyclic face, given by `PartialStarExcision.face_boundary`, and every exterior
face keeps its old successors. Exactly one star face remains. -/
theorem excise_star {d : A} (hd : M.Interior d) :
    ∃ (B : Type z) (_ : Fintype B) (_ : DecidableEq B)
      (N : M.PartialStarExcision d (M.linkSpokes d).toFinset B),
      cycleCount N.face + (M.linkSpokes d).length = cycleCount M.face + 1 := by
  have hne : M.linkSpokes d ≠ [] := by
    have h := M.two_le_linkSpokes_length hd
    rintro hnil
    simp [hnil] at h
  exact excise_remaining M hd (M.linkSpokes d).dropLast []
    (by simpa only [List.nil_append] using (List.dropLast_append_getLast hne).symm)
    (PartialStarExcision.initial hd) (by simp [PartialStarExcision.initial])

end RamseyGroups.MultiplicationTables.LabelledMap
