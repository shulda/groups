module

public import Groups.Acyclic.PictureInput
public import Groups.Acyclic.AcyclicAlphabet
public import Groups.Development.StarReplacement
public import Groups.OrderedPictureAssembly
public import Groups.Transfer.FiniteTransfer
public import Groups.Transfer.ProfileStarCircuit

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

/-- The finite transfer is supplied by the star product theorem and
integer metric EPPA. The other inputs are the acyclic groups and planar
development. -/
theorem finiteOrderedGroupRamsey_of_acyclic_alphabets_and_metricEPPA
    (acyclic : FiniteAcyclicAlphabet.{0} 5)
    (development : HasPlanarDevelopment)
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d) :
    FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_acyclic_alphabets acyclic development
    Transfer.hasStarProfilePreservation eppa

/-- Finite acyclic groups give the sparse picture input at cutoff five. -/
theorem finiteOrderedGroupRamsey_of_planarDevelopment_and_metricEPPA
    (development : HasPlanarDevelopment)
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d) :
    FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_acyclic_alphabets_and_metricEPPA
    (finiteAcyclicAlphabet 5) development eppa

/-- A global replacement of a short interior star is the remaining
diagrammatic input to the ordered Ramsey theorem. -/
def HasShortStarReplacement : Prop :=
  ∀ (I : Type) [Finite I] (G : I → Type) [∀ i, Group (G i)] (X : Type) [Finite X]
    (tables : MultiplicationTables I G X), tables.TrianglesCovered →
    MultiplicationTables.LabelledMap.StarReplacement tables

theorem hasPlanarDevelopment_of_shortStarReplacement
    (replace : HasShortStarReplacement) : HasPlanarDevelopment := by
  intro I _ G _ X _ tables htri hshort
  exact MultiplicationTables.LabelledMap.generator_injective_of_star_replacement
    hshort htri (replace I G X tables htri)

theorem finiteOrderedGroupRamsey_of_shortStarReplacement_and_metricEPPA
    (replace : HasShortStarReplacement)
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d) : FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_planarDevelopment_and_metricEPPA
    (hasPlanarDevelopment_of_shortStarReplacement replace) eppa

/-- Compatible tables with the sparse picture's short-cycle and triangle
conditions inject into their group presentation. -/
theorem hasPlanarDevelopment : HasPlanarDevelopment := by
  intro I _ G _ X _ tables htri hshort
  exact MultiplicationTables.LabelledMap.generator_injective hshort htri

/-- Finite groups equipped with an arbitrary linear order form a Ramsey
class, using bounded integer metric EPPA for the finite quotient. -/
theorem finiteOrderedGroupRamsey_of_metricEPPA
    (eppa : ∀ d, FiniteBoundedMetricsHaveEPPA.{0} d) : FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_planarDevelopment_and_metricEPPA hasPlanarDevelopment eppa

end RamseyGroups
