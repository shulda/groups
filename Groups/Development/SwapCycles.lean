module

public import Groups.Development.PermutationEuler

public section

/-! Splitting a permutation cycle at two of its letters. -/

namespace RamseyGroups.PermutationEuler

open Equiv Equiv.Perm

variable {A : Type*} [DecidableEq A]

private theorem formPerm_append_with_swap (u : List A) (a d : A) (v : List A) :
    (u ++ a :: d :: v).formPerm = (u ++ [a]).formPerm * swap a d * (d :: v).formPerm := by
  induction u with
  | nil => simp [List.formPerm_cons_cons]
  | cons b u ih =>
    cases u with
    | nil => simp [List.formPerm_cons_cons, mul_assoc]
    | cons c u =>
      simp only [List.cons_append, List.formPerm_cons_cons] at ih ⊢
      rw [ih]
      simp only [mul_assoc]

/-- A swap of the two last letters removes the join between the lists. -/
private theorem formPerm_append_swap (u v : List A) {a b : A} (ha : a ∉ v ++ [b]) :
    ((u ++ [a]) ++ (v ++ [b])).formPerm * swap a b =
      (u ++ [a]).formPerm * (v ++ [b]).formPerm := by
  obtain ⟨d, w, hv⟩ := List.exists_cons_of_ne_nil (l := v ++ [b]) (by simp)
  have hd : (v ++ [b]).formPerm b = d := by
    cases v with
    | nil => simp at hv; simp [hv.1]
    | cons c v =>
      have hc : c = d := (List.cons.inj hv).1
      simpa only [List.cons_append, List.formPerm_cons_concat_apply_last] using hc
  have hj : ((u ++ [a]) ++ (v ++ [b])).formPerm =
      (u ++ [a]).formPerm * swap a d * (v ++ [b]).formPerm := by
    rw [hv]
    simpa only [List.append_assoc, List.singleton_append] using formPerm_append_with_swap u a d w
  rw [hj, mul_assoc, mul_swap_eq_swap_mul (v ++ [b]).formPerm,
    List.formPerm_apply_of_notMem ha, hd]
  simp only [mul_assoc, swap_mul_self_mul]

variable [Fintype A]

/-- For a nonempty list without repetitions, the support size minus the
number of nontrivial cycles is one less than its length. -/
private theorem formPerm_cycleSize {l : List A} (hn : l.Nodup) (he : l ≠ []) :
    l.formPerm.cycleType.sum + 1 = l.formPerm.cycleType.card + l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exact (he rfl).elim
  · simp
  · rw [(List.isCycle_formPerm hn (by simp)).cycleType,
      List.support_formPerm_of_nodup _ hn (by simp), List.toFinset_card_of_nodup hn]
    simp only [Multiset.sum_singleton, Multiset.card_singleton, Nat.add_comm]

/-- If the two letters are in the same cycle, right multiplication by
their transposition replaces that cycle by two cycles. -/
theorem cycleCount_mul_swap_of_sameCycle (p : Perm A) {a b : A} (hab : a ≠ b)
    (h : p.SameCycle a b) : cycleCount (p * swap a b) = cycleCount p + 1 := by
  classical
  have ha : a ∈ p.support := mem_support.mpr (fun he => hab (h.eq_of_left he))
  have hb : b ∈ p.toList a := mem_toList_iff.mpr ⟨h, ha⟩
  obtain ⟨d, w, hw⟩ := List.exists_cons_of_ne_nil
    (fun hn => (toList_eq_nil_iff.mp hn) ha)
  have hda : d = a := by simpa [hw] using toList_getElem_zero p a ha
  subst d
  rw [hw, List.mem_cons] at hb
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp (hb.resolve_left hab.symm)
  let l₁ := u ++ [b]
  let l₂ := v ++ [a]
  have hl : l₁ ++ l₂ = (u ++ b :: v) ++ [a] := by simp [l₁, l₂]
  have hn : (a :: (u ++ b :: v)).Nodup := by
    rw [← hw]
    exact nodup_toList p a
  have hnl : (l₁ ++ l₂).Nodup := by
    rw [hl, List.nodup_append_comm]
    exact hn
  have he : ∀ x, x ∈ l₁ ++ l₂ ↔ p.SameCycle a x := by
    intro x
    rw [hl, show ((u ++ b :: v) ++ [a]) = (a :: (u ++ b :: v)).rotate 1 by simp,
      List.mem_rotate, ← hw, mem_toList_iff]
    exact and_iff_left ha
  let q := p.cycleOf a
  let r := q⁻¹ * p
  have hq : (l₁ ++ l₂).formPerm = q := by
    rw [hl, show ((u ++ b :: v) ++ [a]) = (a :: (u ++ b :: v)).rotate 1 by simp,
      List.formPerm_rotate_one _ hn, ← hw, formPerm_toList]
  have hr (x : A) (hx : p.SameCycle a x) : r x = x := by
    change q.symm (p x) = x
    rw [← hx.cycleOf_apply, Equiv.symm_apply_apply]
  have hdrq : Disjoint r q := disjoint_iff_eq_or_eq.mpr fun x => by
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hfactor : p = r * q := by
    rw [hdrq.commute.eq]
    simp [r]
  have hbn : b ∉ l₂ :=
    fun hx => List.disjoint_of_nodup_append hnl (by simp [l₁]) hx
  have hsplit : q * swap a b = l₁.formPerm * l₂.formPerm := by
    rw [← hq, swap_comm a b]
    exact formPerm_append_swap u v hbn
  have hdpq : Disjoint l₁.formPerm l₂.formPerm := disjoint_iff_eq_or_eq.mpr fun x => by
    by_cases hx : x ∈ l₁
    · exact Or.inr <| List.formPerm_apply_of_notMem (List.disjoint_of_nodup_append hnl hx)
    · exact Or.inl <| List.formPerm_apply_of_notMem hx
  have hdr' : Disjoint r (l₁.formPerm * l₂.formPerm) := disjoint_iff_eq_or_eq.mpr fun x => by
    by_cases hx : x ∈ l₁ ++ l₂
    · exact Or.inl (hr x ((he x).mp hx))
    · have hs := not_or.mp (fun h => hx (List.mem_append.mpr h))
      exact Or.inr (by rw [mul_apply, List.formPerm_apply_of_notMem hs.2,
        List.formPerm_apply_of_notMem hs.1])
  have htype : p.cycleType = r.cycleType + q.cycleType := by
    rw [hfactor, hdrq.cycleType_mul]
  have htype' : (p * swap a b).cycleType =
      r.cycleType + (l₁.formPerm.cycleType + l₂.formPerm.cycleType) := by
    rw [hfactor, mul_assoc, hsplit, hdr'.cycleType_mul, hdpq.cycleType_mul]
  have hqsize := formPerm_cycleSize hnl (by simp [l₁, l₂])
  rw [hq, List.length_append] at hqsize
  obtain ⟨hn₁, hn₂, _⟩ := List.nodup_append'.mp hnl
  have h₁ := formPerm_cycleSize hn₁ (by simp [l₁])
  have h₂ := formPerm_cycleSize hn₂ (by simp [l₂])
  have hbound := p.sum_cycleType_le
  have hbound' := (p * swap a b).sum_cycleType_le
  unfold cycleCount
  rw [htype, htype'] at *
  simp only [Multiset.sum_add, Multiset.card_add] at *
  omega

/-- Swapping two letters outside a given orbit preserves that orbit. -/
theorem sameCycle_mul_swap_of_outside (p : Perm A) {a b x y : A}
    (ha : ¬ p.SameCycle x a) (hb : ¬ p.SameCycle x b) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hpow (n : ℕ) : ((p * swap a b) ^ n) x = (p ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : p.SameCycle x ((p ^ n) x) := ⟨n, by rw [zpow_natCast]⟩
      have na : (p ^ n) x ≠ a := fun he => ha (he ▸ hn)
      have nb : (p ^ n) x ≠ b := fun he => hb (he ▸ hn)
      simp only [pow_succ', mul_apply, ih]
      rw [swap_apply_of_ne_of_ne na nb]
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := h.exists_pow_eq'
    exact ⟨n, by rw [zpow_natCast, ← hpow, hn]⟩
  · intro h
    obtain ⟨n, _, hn⟩ := h.exists_pow_eq'
    exact ⟨n, by rw [zpow_natCast, hpow, hn]⟩

end RamseyGroups.PermutationEuler
