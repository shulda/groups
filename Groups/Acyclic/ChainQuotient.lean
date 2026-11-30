module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Finite.Basic

public section

/-!
# Gluing finite chains of involution actions

A chain is assembled by identifying disjoint pairs of boundary points
in consecutive blocks. An involution in the blocks determines an
involution on the quotient when its supports are invariant and its
actions agree whenever it is supported at both ends of a seam.
-/

namespace RamseyGroups

universe u

/-- An oriented identification across a seam, with distinct source and target
blocks and disjoint entry and exit seams. -/
structure ChainSeams (V : Type u) (block : V → ℕ) where
  seam : V → V → Prop
  successor : ∀ ⦃x y⦄, seam x y → block y = block x + 1
  right_unique : ∀ ⦃x y z⦄, seam x y → seam x z → y = z
  left_unique : ∀ ⦃x y z⦄, seam x z → seam y z → x = y
  disjoint : ∀ ⦃x y z⦄, seam x y → seam y z → False

namespace ChainSeams

variable {V : Type u} {block : V → ℕ} (C : ChainSeams V block)

@[expose] def identified (x y : V) : Prop := x = y ∨ C.seam x y ∨ C.seam y x

theorem identified_symm {x y : V} (h : C.identified x y) :
    C.identified y x := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem identified_trans {x y z : V} (hxy : C.identified x y)
    (hyz : C.identified y z) : C.identified x z := by
  rcases hxy with rfl | hxy | hyx
  · exact hyz
  · rcases hyz with rfl | hyz | hzy
    · exact Or.inr (Or.inl hxy)
    · exact (C.disjoint hxy hyz).elim
    · exact Or.inl (C.left_unique hxy hzy)
  · rcases hyz with rfl | hyz | hzy
    · exact Or.inr (Or.inr hyx)
    · exact Or.inl (C.right_unique hyx hyz)
    · exact (C.disjoint hzy hyx).elim

@[expose] def seamSetoid : Setoid V where
  r := C.identified
  iseqv := ⟨fun _ => Or.inl rfl, C.identified_symm, C.identified_trans⟩

abbrev Vertices := Quotient C.seamSetoid

@[expose] def quotientMap (x : V) : C.Vertices := Quotient.mk _ x

theorem quotientMap_eq_iff {x y : V} :
    C.quotientMap x = C.quotientMap y ↔ C.identified x y :=
  Quotient.eq

instance [Finite V] : Finite C.Vertices := by
  unfold Vertices
  infer_instance

/-- No two distinct points in the same block are identified. -/
theorem eq_of_quotientMap_eq_of_block_eq {x y : V}
    (hxy : C.quotientMap x = C.quotientMap y) (hblock : block x = block y) : x = y := by
  rcases (C.quotientMap_eq_iff.mp hxy) with heq | hseam | hseam
  · exact heq
  · have hs := C.successor hseam
    omega
  · have hs := C.successor hseam
    omega

/-- Points in nonconsecutive blocks remain distinct in the quotient. -/
theorem quotientMap_ne_of_separated {x y : V} (h : block x + 1 < block y) :
    C.quotientMap x ≠ C.quotientMap y := by
  intro heq
  rcases (C.quotientMap_eq_iff.mp heq) with rfl | hseam | hseam
  · omega
  · have hs := C.successor hseam
    omega
  · have hs := C.successor hseam
    omega

/-- A partial involution on a chain given by its actions on supported blocks. -/
structure OpenInvolution where
  perm : Equiv.Perm V
  supported : Set V
  involutive : Function.Involutive perm
  support_inv : ∀ ⦃x⦄, x ∈ supported → perm x ∈ supported
  compatible : ∀ ⦃x y⦄, C.seam x y → x ∈ supported → y ∈ supported →
    C.identified (perm x) (perm y)

namespace OpenInvolution

variable {C} (P : C.OpenInvolution)

private def step (x y : C.Vertices) : Prop :=
  ∃ v ∈ P.supported, C.quotientMap v = x ∧ C.quotientMap (P.perm v) = y

private theorem step_symmetric {x y : C.Vertices} (h : P.step x y) : P.step y x := by
  obtain ⟨v, hv, h₁, h₂⟩ := h
  exact ⟨P.perm v, P.support_inv hv, h₂, by simpa only [P.involutive v] using h₁⟩

private theorem step_functional {x y z : C.Vertices} (hy : P.step x y) (hz : P.step x z) :
    y = z := by
  obtain ⟨v, hv, hvx, hvy⟩ := hy
  obtain ⟨w, hw, hwx, hwz⟩ := hz
  rw [← hvy, ← hwz]
  rcases C.quotientMap_eq_iff.mp (hvx.trans hwx.symm) with rfl | hseam | hseam
  · rfl
  · exact C.quotientMap_eq_iff.mpr (P.compatible hseam hv hw)
  · exact (C.quotientMap_eq_iff.mpr (P.compatible hseam hw hv)).symm

private noncomputable def act (x : C.Vertices) : C.Vertices := by
  classical
  exact if h : ∃ y, P.step x y then h.choose else x

private theorem act_of_step {x y : C.Vertices} (hxy : P.step x y) : P.act x = y := by
  classical
  have hex : ∃ z, P.step x z := ⟨y, hxy⟩
  unfold act
  rw [dite_eq_left hex]
  exact P.step_functional hex.choose_spec hxy

private theorem act_involutive : Function.Involutive P.act := by
  classical
  intro x
  by_cases hx : ∃ y, P.step x y
  · obtain ⟨y, hy⟩ := hx
    rw [P.act_of_step hy, P.act_of_step (P.step_symmetric hy)]
  · have hx' : P.act x = x := by
      unfold act
      rw [dite_eq_right hx]
    rw [hx', hx']

/-- Extend the supported edges to an involution by fixing every vertex
with no supported incident edge. -/
noncomputable def glue : Equiv.Perm C.Vertices where
  toFun := P.act
  invFun := P.act
  left_inv := P.act_involutive
  right_inv := P.act_involutive

theorem glue_apply_of_supported {x : V} (hx : x ∈ P.supported) :
    P.glue (C.quotientMap x) = C.quotientMap (P.perm x) :=
  P.act_of_step ⟨x, hx, rfl, rfl⟩

theorem glue_involution (x : C.Vertices) : P.glue (P.glue x) = x :=
  P.act_involutive x

/-- Without a supported representative, the involution fixes the vertex. -/
theorem glue_apply_of_no_support {v : C.Vertices}
    (h : ∀ x ∈ P.supported, C.quotientMap x ≠ v) : P.glue v = v := by
  classical
  have hn : ¬ ∃ y, step P v y := by
    rintro ⟨y, x, hx, hv, _⟩
    exact h x hx hv
  change act P v = v
  rw [act, dite_eq_right hn]

/-- An action on a seam quotient agrees with an action on a larger seam
quotient if the map preserves supported steps and every supported
representative of an image vertex is accounted for. -/
theorem glue_equivariant {V' : Type u} {block' : V' → ℕ} {C' : ChainSeams V' block'}
    (P' : C'.OpenInvolution) (f : C.Vertices → C'.Vertices) (raw : V → V')
    (hf : ∀ x, f (C.quotientMap x) = C'.quotientMap (raw x))
    (hs : ∀ x ∈ P.supported, raw x ∈ P'.supported)
    (hp : ∀ x ∈ P.supported, raw (P.perm x) = P'.perm (raw x))
    (hlift : ∀ v, ∀ y ∈ P'.supported, C'.quotientMap y = f v →
      ∃ x ∈ P.supported, C.quotientMap x = v) :
    ∀ v, f (P.glue v) = P'.glue (f v) := by
  classical
  intro v
  by_cases hv : ∃ x ∈ P.supported, C.quotientMap x = v
  · obtain ⟨x, hx, rfl⟩ := hv
    rw [P.glue_apply_of_supported hx, hf, hf, P'.glue_apply_of_supported (hs x hx), hp x hx]
  · rw [P.glue_apply_of_no_support (fun x hx he => hv ⟨x, hx, he⟩)]
    symm
    exact P'.glue_apply_of_no_support fun y hy he => hv (hlift v y hy he)

end OpenInvolution

end ChainSeams

end RamseyGroups
