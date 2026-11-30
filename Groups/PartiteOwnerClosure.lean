module

public import Groups.PartitePowerGeometry
public import Groups.FreeAttachment

@[expose] public section

namespace RamseyGroups.ProjectedPicture.PartitePower

open Combinatorics

variable {A B C I : Type} {P : ProjectedPicture B C}
  {patterns : Set (A ↪ B)} {α : A ↪ C}

abbrev OwnerTag (P : ProjectedPicture B C) (patterns : Set (A ↪ B)) (α : A ↪ C)
    (I : Type) :=
  Line (ActiveLetter P patterns α) I ⊕ (I → AnyLetter P patterns α)

def chartOwner : Index P patterns α I → OwnerTag P patterns α I
  | .inl (line, _) => .inl line
  | .inr word => .inr word

/-- The common power consists of the rows shared by the owner blocks. -/
def commonPower (p₀ : A ↪ B) : Set (Point P patterns α p₀ I) :=
  {x | owner p₀ x = none}

/-- A whole line image or a whole auxiliary product chart. -/
def ownerBlock (p₀ : A ↪ B) :
    OwnerTag P patterns α I → Set (Point P patterns α p₀ I)
  | .inl line => Set.range (linePoint p₀ line)
  | .inr word => Set.range (productPoint p₀ word)

def ownerTrace (p₀ : A ↪ B) (o : OwnerTag P patterns α I) :
    Set (Point P patterns α p₀ I) :=
  ownerBlock p₀ o ∩ commonPower p₀

theorem mem_ownerBlock_of_private (p₀ : A ↪ B) {o : OwnerTag P patterns α I}
    {x : Point P patterns α p₀ I} (h : owner p₀ x = some o) :
    x ∈ ownerBlock p₀ o := by
  classical
  rcases x with row | (⟨line, x⟩ | ⟨word, b⟩)
  · contradiction
  · have ho : o = .inl line := (Option.some.inj h).symm
    subst o
    refine ⟨x.val, ?_⟩
    have hn : ¬∃ a, P.project x.val = α a :=
      fun ⟨a, ha⟩ => x.property ⟨a, ha.symm⟩
    rw [linePoint, dite_eq_right hn]
  · have ho : o = .inr word := (Option.some.inj h).symm
    subst o
    refine ⟨b.val, ?_⟩
    have hn : ¬∃ a, p₀ a = b.val := b.property
    rw [productPoint, dite_eq_right hn]

theorem owner_of_mem_ownerBlock (p₀ : A ↪ B)
    {o : OwnerTag P patterns α I} {x : Point P patterns α p₀ I}
    (h : x ∈ ownerBlock p₀ o) : owner p₀ x = none ∨ owner p₀ x = some o := by
  rcases o with l | w
  · obtain ⟨x, rfl⟩ := h
    exact owner_linePoint p₀ l x
  · obtain ⟨b, rfl⟩ := h
    exact owner_productPoint p₀ w b

theorem read_row_line_iff (p₀ : A ↪ B) (l : Line (ActiveLetter P patterns α) I)
    {t₀ : I} (h₀ : l.idxFun t₀ = none) (row : Row P α I) :
    Sum.inl row ∈ ownerTrace p₀ (.inl l) ↔
      ∀ t, row.val.2 t = (l.idxFun t).elim (row.val.2 t₀) (fun e => e.val row.val.1) := by
  classical
  constructor
  · rintro ⟨⟨x, hx⟩, _⟩ t
    have hadmissible : ∃ a : A, P.project x = α a := by
      by_contra hn
      simp only [linePoint, dite_eq_right hn, reduceCtorEq] at hx
    obtain ⟨a, ha⟩ := hadmissible
    rw [linePoint_fibre p₀ l (⟨x, ha⟩ : Fibre P α a)] at hx
    have he := congrArg Subtype.val (Sum.inl.inj hx)
    have hpart : a = row.val.1 := congrArg Prod.fst he
    subst a
    have hcoords := congrArg Prod.snd he
    have ht₀ : x = row.val.2 t₀ := by
      simpa only [rowOnLine, h₀, Option.elim_none] using congrFun hcoords t₀
    exact ((congrFun hcoords t).symm).trans (by simp only [rowOnLine, ht₀])
  · intro h
    let x : Fibre P α row.val.1 := ⟨row.val.2 t₀, row.property t₀⟩
    refine ⟨⟨x.val, ?_⟩, rfl⟩
    rw [linePoint_fibre p₀ l x]
    exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (funext fun t => (h t).symm)))

theorem read_row_product_iff (p₀ : A ↪ B) (w : I → AnyLetter P patterns α)
    (row : Row P α I) :
    Sum.inl row ∈ ownerTrace p₀ (.inr w) ↔ ∀ t, row.val.2 t = (w t).val row.val.1 := by
  classical
  constructor
  · rintro ⟨⟨b, hb⟩, _⟩ t
    have hadmissible : ∃ a, p₀ a = b := by
      by_contra hn
      simp only [productPoint, dite_eq_right hn, reduceCtorEq] at hb
    obtain ⟨a, rfl⟩ := hadmissible
    rw [productPoint_mark] at hb
    have he := congrArg Subtype.val (Sum.inl.inj hb)
    have hpart : a = row.val.1 := congrArg Prod.fst he
    subst a
    exact (congrFun (congrArg Prod.snd he) t).symm
  · intro h
    refine ⟨⟨p₀ row.val.1, ?_⟩, rfl⟩
    rw [productPoint_mark]
    exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (funext fun t => (h t).symm)))

/-- Two readable coordinates give the same point of the input picture. -/
def readEqual (p₀ : A ↪ B) (t u : I) : Set (Point P patterns α p₀ I) :=
  {x | ∃ y, read p₀ t x = some y ∧ read p₀ u x = some y}

/-- A coordinate matches a letter in its own part. Equality of the parts
already follows from equality of the read vertex with the letter's value. -/
def matchesLetter (p₀ : A ↪ B) {J : Set P.Index} (t : I) (e : Letter P patterns α J) :
    Set (Point P patterns α p₀ I) :=
  {x | ∃ a, read p₀ t x = some (e.val a)}

theorem row_matchesLetter_iff (p₀ : A ↪ B) {J : Set P.Index} (t : I)
    (e : Letter P patterns α J) (row : Row P α I) :
    Sum.inl row ∈ matchesLetter p₀ t e ↔ row.val.2 t = e.val row.val.1 := by
  constructor
  · rintro ⟨a, ha⟩
    have he := Option.some.inj ha
    have hpart : row.val.1 = a := α.injective ((row.property t).symm.trans
      ((congrArg P.project he).trans (congrFun e.property.1 a)))
    simpa only [← hpart] using he
  · intro h
    exact ⟨row.val.1, congrArg some h⟩

/-- A line's variable coordinates read the same point, and each constant
coordinate reads its fixed letter. -/
def lineTest (p₀ : A ↪ B) (t₀ : I) (line : Line (ActiveLetter P patterns α) I) (t : I) :
    Set (Point P patterns α p₀ I) :=
  (line.idxFun t).elim (readEqual p₀ t₀ t) (fun e => matchesLetter p₀ t e)

theorem ownerTrace_line_eq (p₀ : A ↪ B) (line : Line (ActiveLetter P patterns α) I)
    {t₀ : I} (h₀ : line.idxFun t₀ = none) :
    ownerTrace p₀ (.inl line) = commonPower p₀ ∩ {x | ∀ t, x ∈ lineTest p₀ t₀ line t} := by
  ext x
  rcases x with row | (line' | word)
  · rw [read_row_line_iff p₀ line h₀]
    change (∀ t, row.val.2 t = _) ↔ _ ∧ ∀ t, _
    simp only [commonPower, owner, Set.mem_ofPred_eq, true_and]
    apply forall_congr'
    intro t
    cases ht : line.idxFun t
    · simp [lineTest, ht, readEqual, read, eq_comm]
    · simp [lineTest, ht, row_matchesLetter_iff]
  · simp [ownerTrace, commonPower, owner]
  · simp [ownerTrace, commonPower, owner]

theorem ownerTrace_product_eq (p₀ : A ↪ B) (word : I → AnyLetter P patterns α) :
    ownerTrace p₀ (.inr word) = commonPower p₀ ∩ {x | ∀ t, x ∈ matchesLetter p₀ t (word t)} := by
  ext x
  rcases x with row | (line | word')
  · rw [read_row_product_iff p₀ word]
    simp [commonPower, owner, row_matchesLetter_iff]
  · simp [ownerTrace, commonPower, owner]
  · simp [ownerTrace, commonPower, owner]


section Geometry

variable [Finite A] [Finite B] [Finite I]
  (p₀ : A ↪ B) (j₀ : B ↪ C) (hα : (j₀ ∘ p₀ : A → C) = α)
  {base : Set (B ↪ C)}
  (hbase : ∀ j ∈ base, ∀ k ∈ base, AllowedOverlap patterns (fun a b => j a = k b))
  (hP : P.OverBase base) (hp₀ : p₀ ∈ patterns) (hj₀ : j₀ ∈ base)
  (hoverlap : P.HasAllowedOverlaps patterns)

local notation "Q" => picture (P := P) (patterns := patterns) (I := I) p₀ j₀ hα

include hbase hP hp₀ hj₀ in
theorem closed_commonPower [Nonempty I] : (Q).Closed patterns (commonPower p₀) := by
  obtain ⟨t⟩ := ‹Nonempty I›
  intro i
  obtain ⟨k, hk, hcov⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t i
  convert hk.allowed_domain_of_graph using 1
  ext b
  constructor
  · intro hb
    have hr := (read_ne_none_iff_owner_none p₀ t ((Q).chart i b)).mpr hb
    cases he : read p₀ t ((Q).chart i b) with
    | none => exact (hr he).elim
    | some y =>
        obtain ⟨c, hc⟩ := hcov _ _ he
        exact ⟨c, he.trans (congrArg some hc).symm⟩
  · rintro ⟨c, hc⟩
    exact (read_ne_none_iff_owner_none p₀ t ((Q).chart i b)).mp (by simp [hc])

include hbase hP hp₀ hj₀ hoverlap in
theorem closed_readEqual (t u : I) : (Q).Closed patterns (readEqual p₀ t u) := by
  intro i
  obtain ⟨k, hk, hcovk⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t i
  obtain ⟨l, hl, hcovl⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ u i
  have hh := ((hk.comp (hoverlap k l)).comp hl.symm).allowed_domain_of_graph
  convert hh using 1
  ext b
  constructor
  · rintro ⟨y, ht, hu⟩
    obtain ⟨c, hc⟩ := hcovk _ _ ht
    obtain ⟨d, hd⟩ := hcovl _ _ hu
    exact ⟨b, d, ⟨c, ht.trans (congrArg some hc).symm, hc.trans hd.symm⟩,
      hu.trans (congrArg some hd).symm⟩
  · rintro ⟨b', d, ⟨c, hc, he⟩, hd⟩
    have ht := hc.trans (congrArg some he)
    have hb : b = b' := (Q).project_injective i
      ((project_of_read p₀ j₀ ht).symm.trans (project_of_read p₀ j₀ hd))
    exact ⟨P.chart l d, ht, hb.symm ▸ hd⟩

include hbase hP hp₀ hj₀ hoverlap in
theorem closed_matchesLetter {J : Set P.Index} (t : I) (e : Letter P patterns α J) :
    (Q).Closed patterns (matchesLetter p₀ t e) := by
  intro i
  obtain ⟨k, hk, hcov⟩ := exists_chart_reading p₀ j₀ hα hbase hP hp₀ hj₀ t i
  obtain ⟨l, _, p, hp, he⟩ := e.property.2
  have hh := ((hk.comp (hoverlap k l)).comp (AllowedOverlap.mark p p hp hp)).allowed_domain_of_graph
  convert hh using 1
  ext b
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := hcov _ _ ha
    exact ⟨p a, p a, ⟨c, ha.trans (congrArg some hc).symm, hc.trans (congrFun he a)⟩,
      a, rfl, rfl⟩
  · rintro ⟨_, d, ⟨c, hc, hcd⟩, a, rfl, _⟩
    exact ⟨a, hc.trans (congrArg some (hcd.trans (congrFun he a).symm))⟩

private theorem closed_all_coordinates (S : I → Set (Q).Points)
    (hS : ∀ t, (Q).Closed patterns (S t)) : (Q).Closed patterns {x | ∀ t, x ∈ S t} := by
  classical
  let : Fintype I := Fintype.ofFinite I
  intro i
  exact AllowedOverlap.allowed_iInter (fun t => (Q).chart i ⁻¹' S t) (fun t => hS t i)

include hbase hP hp₀ hj₀ hoverlap in
theorem closed_ownerTrace [Nonempty I] (o : OwnerTag P patterns α I) :
    (Q).Closed patterns (ownerTrace p₀ o) := by
  have common_closed := closed_commonPower (I := I) p₀ j₀ hα hbase hP hp₀ hj₀
  rcases o with l | w
  · obtain ⟨t₀, h₀⟩ := l.proper
    rw [ownerTrace_line_eq p₀ l h₀]
    apply common_closed.inter (closed_all_coordinates p₀ j₀ hα (lineTest p₀ t₀ l) (fun t => ?_))
    cases ht : l.idxFun t with
    | none =>
        simpa [lineTest, ht] using closed_readEqual p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap t₀ t
    | some e =>
        simpa [lineTest, ht] using closed_matchesLetter p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap t e
  · rw [ownerTrace_product_eq p₀ w]
    exact common_closed.inter (closed_all_coordinates p₀ j₀ hα
      (fun t => matchesLetter p₀ t (w t)) (fun t =>
        closed_matchesLetter p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap t (w t)))

theorem chart_range_sub_ownerBlock (i : (Q).Index) :
    Set.range ((Q).chart i) ⊆ ownerBlock p₀ (chartOwner i) := by
  rintro _ ⟨b, rfl⟩
  rcases i with ⟨line, j⟩ | w
  · exact ⟨P.chart j b, rfl⟩
  · exact ⟨b, rfl⟩

theorem chart_mem_foreign_ownerBlock_iff {i : (Q).Index}
    {o : OwnerTag P patterns α I} (ho : chartOwner i ≠ o) (b : B) :
    (Q).chart i b ∈ ownerBlock p₀ o ↔ (Q).chart i b ∈ ownerTrace p₀ o := by
  refine ⟨fun hb => ⟨hb, ?_⟩, fun h => h.1⟩
  rcases owner_of_mem_ownerBlock p₀ hb with hn | hor
  · exact hn
  · have hi := chart_range_sub_ownerBlock p₀ j₀ hα i (Set.mem_range_self b)
    rcases owner_of_mem_ownerBlock p₀ hi with hn | hir
    · exact hn
    · exact (ho (Option.some.inj (hir.symm.trans hor))).elim

include hbase hP hp₀ hj₀ hoverlap in
theorem closed_ownerBlock [Nonempty I] (o : OwnerTag P patterns α I) :
    (Q).Closed patterns (ownerBlock p₀ o) := by
  intro i
  by_cases ho : chartOwner i = o
  · have he : (Q).chart i ⁻¹' ownerBlock p₀ o = Set.univ := by
      ext b
      exact iff_of_true (ho ▸ chart_range_sub_ownerBlock p₀ j₀ hα i (Set.mem_range_self b))
        (Set.mem_univ _)
    rw [he]
    exact AllowedOverlap.allowed_univ
  · have he : (Q).chart i ⁻¹' ownerBlock p₀ o = (Q).chart i ⁻¹' ownerTrace p₀ o := by
      ext b
      exact chart_mem_foreign_ownerBlock_iff p₀ j₀ hα ho b
    rw [he]
    exact closed_ownerTrace p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap o i

include hbase hP hp₀ hj₀ hoverlap in
/-- Each owner block can be isolated through its closed trace on the common power. -/
theorem ownerBlock_separation [Nonempty I] (o : OwnerTag P patterns α I) :
    (Q).ClosedSeparation patterns (ownerBlock p₀ o) (ownerBlock p₀ o \ ownerTrace p₀ o)ᶜ := by
  apply Closed.isolate (closed_ownerBlock p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap o)
    (fun i _ => closed_ownerTrace p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap o i)
  intro i hout x hx hbad
  obtain ⟨b, rfl⟩ := hx
  have htag : chartOwner i ≠ o := fun he => hout (he ▸ chart_range_sub_ownerBlock p₀ j₀ hα i)
  exact hbad.2 ((chart_mem_foreign_ownerBlock_iff p₀ j₀ hα htag b).mp hbad.1)

include hbase hP hp₀ hj₀ hoverlap in
/-- A private vertex separates from any point outside its owner block. -/
theorem separate_private [Nonempty I] {o : OwnerTag P patterns α I}
    {x y : (Q).Points} (hx : owner p₀ x = some o) (hy : y ∉ ownerBlock p₀ o) :
    ∃ L R, (Q).ClosedSeparation patterns L R ∧ x ∈ L \ R ∧ y ∈ R \ L := by
  let S := ownerBlock p₀ o
  let K := ownerTrace p₀ o
  refine ⟨S, (S \ K)ᶜ, ownerBlock_separation p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap o, ?_, ?_⟩
  · have hxS := mem_ownerBlock_of_private p₀ hx
    have hnK : x ∉ K := fun h => by have he := hx.symm.trans h.2; contradiction
    exact ⟨hxS, fun h => h ⟨hxS, hnK⟩⟩
  · exact ⟨fun h => hy h.1, hy⟩

include hbase hP hp₀ hj₀ hoverlap in
theorem separate_private_owners [Nonempty I] {o o' : OwnerTag P patterns α I}
    {x y : (Q).Points} (hx : owner p₀ x = some o) (hy : owner p₀ y = some o')
    (hoo : o ≠ o') :
    ∃ L R, (Q).ClosedSeparation patterns L R ∧ x ∈ L \ R ∧ y ∈ R \ L := by
  apply separate_private p₀ j₀ hα hbase hP hp₀ hj₀ hoverlap hx
  intro hy'
  rcases owner_of_mem_ownerBlock p₀ hy' with hn | he
  · have he := hy.symm.trans hn
    contradiction
  · exact hoo (Option.some.inj (he.symm.trans hy))

end Geometry

end RamseyGroups.ProjectedPicture.PartitePower
