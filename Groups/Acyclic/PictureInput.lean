module

public import Groups.Acyclic.Grouping
public import Groups.PicturePruneStep

public section

/-! The precise finite-group input for the short-cycle pruning step. -/

namespace RamseyGroups

theorem hasCutoffFiveCosetGroups_of_alphabets (h : FiniteAcyclicAlphabet.{0} 5) :
    HasCutoffFiveCosetGroups := by
  intro I _ privates L
  obtain ⟨G, group, finG, K, hinter, hbot, htop, hprivate, _, hcard, hcontraction⟩ :=
    exists_acyclic_mark_groups_of_alphabets 5 h privates L
  exact ⟨G, group, finG, K, hinter, hbot, htop, hprivate, hcard, hcontraction⟩

end RamseyGroups
