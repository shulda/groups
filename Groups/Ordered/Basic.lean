module

public import Groups.OrderedSeed
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Ordered groups in this file carry arbitrary linear orders. -/

namespace RamseyGroups

open Function

universe u v w

/-- A group homomorphism that preserves the given orders strictly. -/
structure OrderedGroupEmbedding (A : Type u) (B : Type v)
    [Group A] [LinearOrder A] [Group B] [LinearOrder B] where
  toMonoidHom : A →* B
  strictMono' : StrictMono toMonoidHom

namespace OrderedGroupEmbedding

variable {A : Type u} {B : Type v} {C : Type w}
variable [Group A] [LinearOrder A] [Group B] [LinearOrder B] [Group C] [LinearOrder C]

instance : FunLike (OrderedGroupEmbedding A B) A B where
  coe f := f.toMonoidHom
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    have hfg : f = g := MonoidHom.ext (fun x => congrFun h x)
    subst g
    rfl

@[ext]
theorem ext {f g : OrderedGroupEmbedding A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

theorem strictMono (f : OrderedGroupEmbedding A B) : StrictMono f :=
  f.strictMono'

theorem injective (f : OrderedGroupEmbedding A B) : Injective f :=
  f.strictMono.injective

def toEmbedding (f : OrderedGroupEmbedding A B) : A ↪ B :=
  ⟨f, f.injective⟩

@[simp]
theorem map_one (f : OrderedGroupEmbedding A B) : f 1 = 1 :=
  f.toMonoidHom.map_one

@[simp]
theorem map_mul (f : OrderedGroupEmbedding A B) (a b : A) : f (a * b) = f a * f b :=
  f.toMonoidHom.map_mul a b

def id (A : Type u) [Group A] [LinearOrder A] : OrderedGroupEmbedding A A :=
  ⟨MonoidHom.id A, strictMono_id⟩

def comp (g : OrderedGroupEmbedding B C) (f : OrderedGroupEmbedding A B) :
    OrderedGroupEmbedding A C :=
  ⟨g.toMonoidHom.comp f.toMonoidHom, g.strictMono.comp f.strictMono⟩

@[simp]
theorem comp_apply (g : OrderedGroupEmbedding B C) (f : OrderedGroupEmbedding A B) (a : A) :
    g.comp f a = g (f a) :=
  rfl

/-- Two ordered embeddings with the same image have the same enumeration. -/
theorem eq_of_range_eq [Finite A] {f g : OrderedGroupEmbedding A B}
    (h : Set.range f = Set.range g) : f = g := by
  let : Fintype A := Fintype.ofFinite A
  exact DFunLike.coe_injective (eq_of_strictMono_of_range_eq f.strictMono g.strictMono h)

end OrderedGroupEmbedding

/-- The finite Ramsey arrow for embeddings of groups with arbitrary linear orders. -/
def HasRamseyArrow (A : Type u) (B : Type v) (C : Type w)
    [Group A] [LinearOrder A] [Group B] [LinearOrder B] [Group C] [LinearOrder C]
    (r : ℕ) : Prop :=
  ∀ colour : OrderedGroupEmbedding A C → Fin r,
    ∃ copy : OrderedGroupEmbedding B C,
      ∀ a b : OrderedGroupEmbedding A B, colour (copy.comp a) = colour (copy.comp b)

theorem hasRamseyArrow_self_of_subsingleton (A : Type u) (B : Type v)
    [Group A] [LinearOrder A] [Group B] [LinearOrder B]
    [Subsingleton (OrderedGroupEmbedding A B)] (r : ℕ) :
    HasRamseyArrow A B B r := by
  intro colour
  exact ⟨OrderedGroupEmbedding.id B, fun a b => by rw [Subsingleton.elim a b]⟩

/-- The statement of the ordered finite-group Ramsey property. -/
def FiniteOrderedGroupRamsey : Prop :=
  ∀ (A B : Type) [Group A] [LinearOrder A] [Finite A]
    [Group B] [LinearOrder B] [Finite B] (r : ℕ), 0 < r →
    ∃ (C : Type) (_ : Group C) (_ : LinearOrder C) (_ : Finite C), HasRamseyArrow A B C r

end RamseyGroups
