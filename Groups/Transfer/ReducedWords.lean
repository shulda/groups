module

public import Mathlib.GroupTheory.PushoutI

@[expose] public section

/-!
# Reduced words in a factor of an amalgam

If the product of a reduced word is in the image of one factor, then every
letter lies in that factor. Applied to each binary amalgam of a star, this is
the first normal-form test for a return to the central group.
-/

namespace RamseyGroups
namespace Transfer

open Monoid

variable {ι H : Type*} {G : ι → Type*} [Group H] [∀ i, Group (G i)]
variable {φ : ∀ i, H →* G i}

/-- A reduced word that represents a point of the image of a factor contains
only letters from that factor. -/
theorem letter_index_eq_of_reduced_mem_factor (hφ : ∀ j, Function.Injective (φ j))
    {w : CoprodI.Word G} (hw : PushoutI.Reduced φ w) {i : ι}
    (h : PushoutI.ofCoprodI (φ := φ) w.prod ∈ (PushoutI.of (φ := φ) i).range) :
    ∀ a ∈ w.toList, a.1 = i := by
  classical
  obtain ⟨x, hx⟩ := h
  by_cases hb : x ∈ (φ i).range
  · obtain ⟨z, rfl⟩ := hb
    have hz : PushoutI.ofCoprodI (φ := φ) w.prod ∈ (PushoutI.base φ).range :=
      ⟨z, (PushoutI.of_apply_eq_base φ i z).symm.trans hx⟩
    rw [hw.eq_empty_of_mem_range hφ hz]
    simp
  · have hx1 : x ≠ 1 := fun h => hb (h.symm ▸ (φ i).range.one_mem)
    let singleton := CoprodI.Word.cons x (CoprodI.Word.empty : CoprodI.Word G)
      (by simp [CoprodI.Word.fstIdx]) hx1
    have hs : PushoutI.Reduced φ singleton := by
      intro a ha
      change a ∈ [⟨i, x⟩] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact hb
    obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty φ hφ
    obtain ⟨nw, hnw, hmw⟩ := hw.exists_normalWord_prod_eq d
    obtain ⟨ns, hns, hms⟩ := hs.exists_normalWord_prod_eq d
    have hprod : nw.prod = ns.prod := by
      rw [hnw, hns]
      simpa [singleton] using hx.symm
    have heq : nw = ns := PushoutI.NormalWord.prod_injective hprod
    have hindices : w.toList.map Sigma.fst = [i] := by
      rw [← hmw, heq, hms]
      rfl
    intro a ha
    simpa [hindices] using List.mem_map_of_mem (f := Sigma.fst) ha

end Transfer
end RamseyGroups
