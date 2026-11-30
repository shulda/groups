module

public import Groups.Transfer.ReducedWords

@[expose] public section

/-!
# Embeddings of amalgamated products

Maps between compatible diagrams of injective group homomorphisms induce a map
of amalgams. If no letter outside the old base is sent into the new base,
reduced words stay reduced, the map reflects membership in the base, and the
map of amalgams is injective.
-/

namespace RamseyGroups
namespace Transfer

open Monoid

variable {ι B C : Type*} {P Q : ι → Type*}
  [Group B] [Group C] [∀ i, Group (P i)] [∀ i, Group (Q i)]
  {p : ∀ i, B →* P i} {q : ∀ i, C →* Q i}
  (f : ∀ i, P i →* Q i) (fBase : B →* C)
  (compat : ∀ i, (f i).comp (p i) = (q i).comp fBase)

def amalgamMap : PushoutI p →* PushoutI q :=
  PushoutI.lift (fun i => (PushoutI.of (φ := q) i).comp (f i))
    ((PushoutI.base q).comp fBase) (by
      intro i
      rw [MonoidHom.comp_assoc, compat i, ← MonoidHom.comp_assoc, PushoutI.of_comp_eq_base])

@[simp]
theorem amalgamMap_of (i : ι) (x : P i) :
    amalgamMap f fBase compat (PushoutI.of i x) = PushoutI.of i (f i x) := by
  unfold amalgamMap
  exact PushoutI.lift_of (φ := p) _ _ _ x

@[simp]
theorem amalgamMap_base (x : B) :
    amalgamMap f fBase compat (PushoutI.base p x) = PushoutI.base q (fBase x) :=
  PushoutI.lift_base _ _ _ x

private def mapWord (hf : ∀ i, Function.Injective (f i)) (w : CoprodI.Word P) :
    CoprodI.Word Q where
  toList := w.toList.map (fun x => ⟨x.1, f x.1 x.2⟩)
  ne_one := by
    intro x hx h1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    apply w.ne_one y hy (hf y.1 _)
    exact h1.trans (map_one _).symm
  chain_ne := by
    rw [List.isChain_map]
    exact w.chain_ne

private theorem mapWord_reduced (hf : ∀ i, Function.Injective (f i))
    (hreflect : ∀ i x, f i x ∈ (q i).range → x ∈ (p i).range)
    {w : CoprodI.Word P} (hw : PushoutI.Reduced p w) :
    PushoutI.Reduced q (mapWord f hf w) := by
  intro x hx h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hw y hy (hreflect y.1 y.2 h)

private theorem amalgamMap_word (hf : ∀ i, Function.Injective (f i)) (w : CoprodI.Word P) :
    amalgamMap f fBase compat (PushoutI.ofCoprodI w.prod) =
      PushoutI.ofCoprodI (mapWord f hf w).prod := by
  simp only [CoprodI.Word.prod, map_list_prod, List.map_map, mapWord, Function.comp_def,
    PushoutI.ofCoprodI_of, amalgamMap_of]

private theorem normalWord_reduced {t : PushoutI.NormalWord.Transversal p}
    (w : PushoutI.NormalWord t) : PushoutI.Reduced p w.toWord := by
  rintro ⟨i, x⟩ hx hrange
  have hxT := w.normalized i x hx
  have h₁ := (t.compl i).equiv_snd_eq_self_of_mem_of_one_mem (one_mem _) hxT
  have h₂ := (t.compl i).equiv_snd_eq_one_of_mem_of_one_mem (t.one_mem i) hrange
  exact w.ne_one ⟨i, x⟩ hx (congrArg Subtype.val (h₁.symm.trans h₂))

theorem amalgamMap_mem_base_iff (hp : ∀ i, Function.Injective (p i))
    (hq : ∀ i, Function.Injective (q i)) (hf : ∀ i, Function.Injective (f i))
    (hreflect : ∀ i x, f i x ∈ (q i).range → x ∈ (p i).range) (x : PushoutI p) :
    amalgamMap f fBase compat x ∈ (PushoutI.base q).range ↔
      x ∈ (PushoutI.base p).range := by
  constructor
  · intro hx
    obtain ⟨t⟩ := PushoutI.NormalWord.transversal_nonempty p hp
    classical
    let w := PushoutI.NormalWord.equiv (d := t) x
    have hw : w.prod = x := (PushoutI.NormalWord.equiv (d := t)).left_inv x
    have hword : PushoutI.ofCoprodI (mapWord f hf w.toWord).prod ∈ (PushoutI.base q).range := by
      rw [← hw, PushoutI.NormalWord.prod, map_mul, amalgamMap_base, amalgamMap_word f fBase compat hf]
        at hx
      exact ((PushoutI.base q).range.mul_mem_cancel_left ⟨_, rfl⟩).mp hx
    have hnil := (mapWord_reduced f hf hreflect (normalWord_reduced w)).eq_empty_of_mem_range hq hword
    have hnil' : (w.toWord.toList.map fun y => (⟨y.1, f y.1 y.2⟩ : Sigma Q)) = [] :=
      congrArg CoprodI.Word.toList hnil
    have hword0 : w.toWord = CoprodI.Word.empty :=
      CoprodI.Word.ext (List.map_eq_nil_iff.mp hnil')
    exact ⟨w.head, by rw [← hw, PushoutI.NormalWord.prod, hword0]; simp⟩
  · rintro ⟨b, rfl⟩
    exact ⟨fBase b, (amalgamMap_base f fBase compat b).symm⟩

theorem amalgamMap_injective (hp : ∀ i, Function.Injective (p i))
    (hq : ∀ i, Function.Injective (q i)) (hf : ∀ i, Function.Injective (f i))
    (hreflect : ∀ i x, f i x ∈ (q i).range → x ∈ (p i).range)
    (hfBase : Function.Injective fBase) :
    Function.Injective (amalgamMap f fBase compat) := by
  intro x y heq
  have h : amalgamMap f fBase compat (x⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  have hx : amalgamMap f fBase compat (x⁻¹ * y) ∈ (PushoutI.base q).range :=
    h.symm ▸ (PushoutI.base q).range.one_mem
  obtain ⟨b, hb⟩ :=
    (amalgamMap_mem_base_iff f fBase compat hp hq hf hreflect (x⁻¹ * y)).mp hx
  have hq1 : PushoutI.base q (fBase b) = PushoutI.base q (fBase 1) := by
    rw [← amalgamMap_base f fBase compat, hb, h, map_one, map_one]
  have hb1 := hfBase (PushoutI.base_injective hq hq1)
  exact eq_of_inv_mul_eq_one (by rw [← hb, hb1, map_one])

theorem amalgamMap_mem_factor_iff (hp : ∀ i, Function.Injective (p i))
    (hq : ∀ i, Function.Injective (q i)) (hf : ∀ i, Function.Injective (f i))
    (hreflect : ∀ i x, f i x ∈ (q i).range → x ∈ (p i).range)
    (i : ι) (x : PushoutI p) :
    amalgamMap f fBase compat x ∈ (PushoutI.of (φ := q) i).range ↔
      x ∈ (PushoutI.of (φ := p) i).range := by
  constructor
  · intro hx
    obtain ⟨t⟩ := PushoutI.NormalWord.transversal_nonempty p hp
    classical
    let w := PushoutI.NormalWord.equiv (d := t) x
    have hw : w.prod = x := (PushoutI.NormalWord.equiv (d := t)).left_inv x
    have hword : PushoutI.ofCoprodI (mapWord f hf w.toWord).prod ∈
        (PushoutI.of (φ := q) i).range := by
      rw [← hw, PushoutI.NormalWord.prod, map_mul, amalgamMap_base, amalgamMap_word f fBase compat hf]
        at hx
      exact ((PushoutI.of (φ := q) i).range.mul_mem_cancel_left
        ⟨_, PushoutI.of_apply_eq_base _ i _⟩).mp hx
    have hindices := letter_index_eq_of_reduced_mem_factor hq
      (mapWord_reduced f hf hreflect (normalWord_reduced w)) hword
    rw [← hw, PushoutI.NormalWord.prod]
    refine (PushoutI.of (φ := p) i).range.mul_mem ⟨_, PushoutI.of_apply_eq_base _ i _⟩ ?_
    simp only [CoprodI.Word.prod, map_list_prod, List.map_map, Function.comp_def,
      PushoutI.ofCoprodI_of]
    apply (PushoutI.of (φ := p) i).range.list_prod_mem
    rintro _ hy
    obtain ⟨⟨j, a⟩, ha, rfl⟩ := List.mem_map.mp hy
    have hj : j = i := hindices ⟨j, f j a⟩ (List.mem_map_of_mem ha)
    subst j
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨f i a, (amalgamMap_of f fBase compat i a).symm⟩

end Transfer
end RamseyGroups
