import Groups.Ordered.Main
import AllThoseEPPA.IntegerMetricEPPA

namespace RamseyGroups

universe u

/-- The upstream EPPA theorem supplies the bounded integral metric input. -/
theorem finiteBoundedMetricsHaveEPPA (D : ℕ) : FiniteBoundedMetricsHaveEPPA.{u} D := by
  intro X _ A
  let source : AllThoseEPPA.IntegerMetric.BoundedNatMetric D X := {
    dist := A.dist
    dist_self := A.dist_self
    eq_of_dist_eq_zero := A.eq_of_dist_eq_zero
    dist_symm := A.dist_symm
    dist_triangle := A.dist_triangle
    dist_le := A.dist_le }
  obtain ⟨Y, hY, B, f, hf, heppa⟩ := AllThoseEPPA.IntegerMetric.eppa D source
  let target : BoundedNatMetric D Y :=
    ⟨B.dist, B.dist_self, B.eq_of_dist_eq_zero, B.dist_symm, B.dist_triangle, B.dist_le⟩
  exact ⟨Y, hY, target, f, hf, heppa⟩

/-- The ordered Ramsey reduction with metric EPPA supplied by AllThoseEPPA. -/
theorem finiteOrderedGroupRamsey_of_planarDevelopment
    (development : HasPlanarDevelopment) : FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_planarDevelopment_and_metricEPPA development
    finiteBoundedMetricsHaveEPPA

/-- With metric EPPA supplied, only global short star replacement remains. -/
theorem finiteOrderedGroupRamsey_of_shortStarReplacement
    (replace : HasShortStarReplacement) : FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_shortStarReplacement_and_metricEPPA replace
    finiteBoundedMetricsHaveEPPA

/-- The class of finite groups equipped with an arbitrary linear order
has the Ramsey property. -/
theorem finiteOrderedGroupRamsey : FiniteOrderedGroupRamsey :=
  finiteOrderedGroupRamsey_of_metricEPPA finiteBoundedMetricsHaveEPPA

end RamseyGroups
