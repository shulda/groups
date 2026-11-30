module

public import Groups.Acyclic.ChainModelExtension
public import Groups.Acyclic.QuotientChainAdmissibility

public section

namespace RamseyGroups

open AcyclicQuotients

universe u

/-- Every finite alphabet has a finite involution-generated group with
generator deletion maps and the prescribed short-coset-cycle cutoff. -/
theorem finiteAcyclicAlphabet (d : ℕ) : FiniteAcyclicAlphabet.{u} d := by
  apply finiteAcyclicAlphabet_of_coherentExtensions
  intro I _
  apply coherent_extensions_of_admissible_chains
  · intro S old Q coherent n hn D anchor proper separated
    exact admissible_ownChain_of_coherence old Q coherent hn D anchor
      (fun i => (proper i).le) separated
  · exact fun _ old Q coherent => WordQuotient.alphabet_inter_of_coherent old Q coherent

end RamseyGroups
