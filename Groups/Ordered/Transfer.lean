module

public import Groups.Ordered.Basic

@[expose] public section

/-! Read back a marked Ramsey family after transferring its tables to a finite group. -/

namespace RamseyGroups

open Function

universe u v w x y j

variable {A : Type u} {B : Type v} {C : Type w} {X : Type x}
variable [Group A] [LinearOrder A] [Group B] [LinearOrder B] [Group C]
variable {J : Type j}

/-- An arbitrary label order, with ties broken by an enumeration of the finite carrier. -/
@[instance_reducible]
noncomputable def orderFromLabels [Finite C] [LinearOrder X] (label : C → X) :
    LinearOrder C :=
  letI : Fintype C := Fintype.ofFinite C
  let index := Fintype.equivFin C
  LinearOrder.lift' (fun c => toLex (label c, index c)) fun _ _ h =>
    index.injective (congrArg Prod.snd (toLex.injective h))

omit [Group B] [Group C] in
private theorem strictMono_of_strictMono_labels [Finite C] [LinearOrder X]
    (label : C → X) (f : B → C) (h : StrictMono (label ∘ f)) :
    @StrictMono B C _ (orderFromLabels label).toPreorder f := by
  let : Fintype C := Fintype.ofFinite C
  intro a b hab
  change toLex (label (f a), Fintype.equivFin C (f a)) <
    toLex (label (f b), Fintype.equivFin C (f b))
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (h hab))

/-- A Ramsey family of tables. The marked copies of `A` are coloured by their images. -/
def HasRamseyCharts (chart : J → B ↪ X) (r : ℕ) : Prop :=
  ∀ colour : Set X → Fin r, ∃ i : J,
    ∀ a b : OrderedGroupEmbedding A B,
      colour (Set.range (chart i ∘ a)) = colour (Set.range (chart i ∘ b))

/-- A finite-host transfer keeps point labels and synchronizes colours across lifted tables. -/
structure ChartTransfer (chart : J → B ↪ X) (r : ℕ) where
  label : C → X
  Lifts : J → Type w
  lift : ∀ i, Lifts i → B →* C
  agrees : ∀ i k b, label (lift i k b) = chart i b
  synchronize :
    ∀ colour : Set C → Fin r,
      ∃ (chosen : ∀ i, Lifts i) (readback : Set X → Fin r),
        ∀ i (a : OrderedGroupEmbedding A B),
          colour (Set.range (lift i (chosen i) ∘ a)) = readback (Set.range (chart i ∘ a))

private noncomputable def colourByImage [LinearOrder C] {r : ℕ} (fallback : Fin r)
    (colour : OrderedGroupEmbedding A C → Fin r) (s : Set C) : Fin r :=
  open Classical in
  if h : ∃ f : OrderedGroupEmbedding A C, Set.range f = s
  then colour (Classical.choose h)
  else fallback

private theorem colourByImage_range [LinearOrder C] [Finite A] {r : ℕ} (fallback : Fin r)
    (colour : OrderedGroupEmbedding A C → Fin r) (f : OrderedGroupEmbedding A C) :
    colourByImage fallback colour (Set.range f) = colour f := by
  classical
  unfold colourByImage
  split
  · rename_i h
    exact congrArg colour (OrderedGroupEmbedding.eq_of_range_eq (Classical.choose_spec h))
  · rename_i h
    exact (h ⟨f, rfl⟩).elim

/-- The finite-host transfer yields the ordered Ramsey arrow once the charts are Ramsey. -/
theorem hasRamseyArrow_of_transfer [Finite A] [Finite C] [LinearOrder X]
    {chart : J → B ↪ X} {r : ℕ} (hr : 0 < r)
    (monotoneChart : ∀ i, StrictMono (chart i))
    (ramsey : HasRamseyCharts (A := A) chart r)
    (transfer : ChartTransfer (A := A) (C := C) chart r) :
    ∃ order : LinearOrder C, @HasRamseyArrow A B C _ _ _ _ _ order r := by
  let : LinearOrder C := orderFromLabels transfer.label
  refine ⟨inferInstance, ?_⟩
  intro colour
  let setColour := colourByImage ⟨0, hr⟩ colour
  obtain ⟨chosen, readback, synchronized⟩ := transfer.synchronize setColour
  obtain ⟨i, monochromatic⟩ := ramsey readback
  let copy : OrderedGroupEmbedding B C :=
    ⟨transfer.lift i (chosen i), strictMono_of_strictMono_labels transfer.label
      (transfer.lift i (chosen i)) (by
      intro a b hab
      simpa only [Function.comp_apply, transfer.agrees] using monotoneChart i hab)⟩
  refine ⟨copy, ?_⟩
  intro a b
  have colour_agrees (e : OrderedGroupEmbedding A B) :
      colour (copy.comp e) = readback (Set.range (chart i ∘ e)) :=
    (colourByImage_range ⟨0, hr⟩ colour (copy.comp e)).symm.trans (synchronized i e)
  rw [colour_agrees a, colour_agrees b]
  exact monochromatic a b

/-- Carry labels back from a group development to the original point set. -/
noncomputable def ChartTransfer.restrictLabels {Y : Type y} [Nonempty X]
    {chart : J → B ↪ X} {r : ℕ} (pointMap : X ↪ Y)
    (transfer : ChartTransfer (A := A) (C := C) (fun i => (chart i).trans pointMap) r) :
    ChartTransfer (A := A) (C := C) chart r where
  label c := invFun pointMap (transfer.label c)
  Lifts := transfer.Lifts
  lift := transfer.lift
  agrees i k b := by
    rw [transfer.agrees]
    exact leftInverse_invFun pointMap.injective (chart i b)
  synchronize colour := by
    obtain ⟨chosen, readback, synchronized⟩ := transfer.synchronize colour
    refine ⟨chosen, fun s => readback (pointMap '' s), ?_⟩
    intro i a
    have ranges :
        Set.range (((chart i).trans pointMap) ∘ a) = pointMap '' Set.range (chart i ∘ a) := by
      rw [← Set.range_comp]
      rfl
    exact (synchronized i a).trans (congrArg readback ranges)

end RamseyGroups
