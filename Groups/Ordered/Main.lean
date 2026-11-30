module

public import Groups.Acyclic.PictureInput
public import Groups.OrderedPictureAssembly
public import Groups.Transfer.FiniteTransfer

public section

namespace RamseyGroups

/-- The ordered Ramsey theorem from the finite acyclic group input, planar
development, bounded profile preservation, and bounded integer metric EPPA. -/
theorem finiteOrderedGroupRamsey_of_acyclic_alphabets
    (acyclic : FiniteAcyclicAlphabet.{0} 5)
    (development : HasPlanarDevelopment)
    (preservation : Transfer.HasStarProfilePreservation)
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d) :
    FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_sparsePictures
    (ProjectedPicture.hasFiniteSparsePictures_of_cutoffFive
      (hasCutoffFiveCosetGroups_of_alphabets acyclic))
    development
    (hasFiniteFamilyTransfer_of_subgroupTransfer
      (Transfer.hasSubgroupFamilyTransfer_of_star_preservation preservation eppa))

end RamseyGroups
