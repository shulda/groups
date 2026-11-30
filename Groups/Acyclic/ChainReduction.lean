module

public import Groups.Acyclic.ChainTransport

public section

/-!
# Earlier alphabet relations hold on open chains

Within each retained alphabet, a vertex lies in a restricted fragment interval.
Such an interval is either a translate of a proper-mask chain in the earlier
group, or is covered by one block carrying the entire retained alphabet.
-/

namespace RamseyGroups.CayleyChain

open scoped Pointwise

universe u v

variable {I : Type u} {G H : Type v} [Group G] [Group H]
variable {s : I → G} {t : I → H} {M : Set I}

private theorem eval_comp_eq_of_word (f : H →* G)
    (hletter : ∀ a ∈ M, f (t a) = s a) {w : FreeGroup I}
    (hw : w ∈ alphabetSubgroup FreeGroup.of M) :
    FreeGroup.lift s w = f (FreeGroup.lift t w) := by
  refine Subgroup.closure_induction
    (p := fun v _ => FreeGroup.lift s v = f (FreeGroup.lift t v)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, ha, rfl⟩
    simpa only [FreeGroup.lift_apply_of] using (hletter a ha).symm
  · simp
  · intro x y _ _ hx hy
    simp only [map_mul, hx, hy]
  · intro x _ hx
    simp only [map_inv, hx]

private theorem representation_eq_one_of_translated {n : ℕ} (f : H →* G)
    (hf : Function.Injective f) (g : G) (D : Fin n → Set I) (base : Fin n → H)
    (hletter : ∀ i, ∀ a ∈ D i, f (t a) = s a)
    (anchor : Fin n → G) (hbase : translated f g base = anchor)
    (hdisjoint : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      ¬ ∃ x : G, x ∈ anchor i • (alphabetSubgroup s (D i) : Set G) ∧
        x ∈ anchor j • (alphabetSubgroup s (D j) : Set G) ∧
        x ∈ anchor k • (alphabetSubgroup s (D k) : Set G))
    (hsinv : ∀ a, s a * s a = 1) (htinv : ∀ a, t a * t a = 1)
    (w : FreeGroup I)
    (hmodel : ∀ (h : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      ¬ ∃ x : H, x ∈ base i • (alphabetSubgroup t (D i) : Set H) ∧
        x ∈ base j • (alphabetSubgroup t (D j) : Set H) ∧
        x ∈ base k • (alphabetSubgroup t (D k) : Set H)),
      representation t D base h htinv w = 1) :
    representation s D anchor hdisjoint hsinv w = 1 := by
  subst anchor
  ext y
  obtain ⟨x, rfl⟩ := (translatedEquiv f hf g base hletter hdisjoint).surjective y
  rw [← translatedEquiv_word f hf g base hletter hdisjoint hsinv htinv w x,
    hmodel, Equiv.Perm.one_apply, Equiv.Perm.one_apply]

/-- Every action on a bounded open chain respects earlier relations supported
on the retained alphabet. The earlier group need only model proper-mask chains
of the same length bound. -/
theorem representation_eq_one_on_sublanguage {n d : ℕ}
    (D : Fin n → Set I) (anchor : Fin n → G) (hn : n ≤ d)
    (hdisjoint : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      ¬ ∃ x : G, x ∈ anchor i • (alphabetSubgroup s (D i) : Set G) ∧
        x ∈ anchor j • (alphabetSubgroup s (D j) : Set G) ∧
        x ∈ anchor k • (alphabetSubgroup s (D k) : Set G))
    (hsinv : ∀ a, s a * s a = 1) (htinv : ∀ a, t a * t a = 1)
    (hinter : ∀ U V, alphabetSubgroup s U ⊓ alphabetSubgroup s V = alphabetSubgroup s (U ∩ V))
    (f : H →* G) (hf : Function.Injective f) (hfM : f.range = alphabetSubgroup s M)
    (hletter : ∀ a ∈ M, f (t a) = s a)
    (hmodel : ∀ (m : ℕ), m ≤ d → ∀ (E : Fin m → Set I) (base : Fin m → H),
      (∀ i, E i ⊂ M) →
      ∀ (h : ∀ i j k : Fin m, j.val = i.val + 1 → k.val = j.val + 1 →
        ¬ ∃ x : H, x ∈ base i • (alphabetSubgroup t (E i) : Set H) ∧
          x ∈ base j • (alphabetSubgroup t (E j) : Set H) ∧
          x ∈ base k • (alphabetSubgroup t (E k) : Set H)),
      ∀ w : FreeGroup I, FreeGroup.lift t w = 1 → representation t E base h htinv w = 1)
    {w : FreeGroup I} (hw : w ∈ alphabetSubgroup FreeGroup.of M)
    (hev : FreeGroup.lift t w = 1) :
    representation s D anchor hdisjoint hsinv w = 1 := by
  classical
  ext v
  induction v using Quotient.inductionOn with
  | _ x =>
    obtain ⟨A, y, he⟩ := exists_fragmentInterval s D anchor M hinter x
    have hmap : A.vertexMap hinter hdisjoint (Quotient.mk _ y) = Quotient.mk _ x :=
      congrArg (Quotient.mk _) he
    rw [← hmap, ← A.vertexMap_word hinter hdisjoint hsinv hw, Equiv.Perm.one_apply]
    congr 1
    by_cases hfull : ∃ i, A.masks i = M
    · obtain ⟨i, hi⟩ := hfull
      obtain ⟨b, hb⟩ := A.represented_in_full_block hinter hdisjoint i hi (Quotient.mk _ y)
      rw [hb]
      have hwi : w ∈ alphabetSubgroup FreeGroup.of (A.masks i) := hi.symm ▸ hw
      obtain ⟨c, hc, hact⟩ := representation_apply_in_block s A.masks A.base
        (A.disjoint hinter hdisjoint) hsinv i hwi b
      have hevs : FreeGroup.lift s w = 1 := by
        rw [eval_comp_eq_of_word f hletter hw, hev, map_one]
      have hcb : c = b := Subtype.ext (by simp [hc, hevs])
      rwa [hcb] at hact
    · have hproper (i : Fin A.size) : A.masks i ⊂ M :=
        Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right, fun h => hfull ⟨i, h⟩⟩
      obtain ⟨g, hg⟩ := A.exists_leftCoset hinter
      have hpre (i : Fin A.size) : ∃ b : H, g * f b = A.base i := by
        have hmem := (mem_leftCoset_iff _).1 (hg i)
        rw [SetLike.mem_coe, ← hfM] at hmem
        obtain ⟨b, hb⟩ := hmem
        exact ⟨b, by simp [hb]⟩
      choose b hb using hpre
      have hact :=
        representation_eq_one_of_translated f hf g A.masks b
          (fun i a ha => hletter a ha.2) A.base (funext hb)
          (A.disjoint hinter hdisjoint) hsinv htinv w
          (fun h => hmodel A.size ((Nat.le_add_left _ _).trans (A.bound.trans hn))
            A.masks b hproper h w hev)
      simp only [hact, Equiv.Perm.one_apply]

end RamseyGroups.CayleyChain
