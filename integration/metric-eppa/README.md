# Integer metric EPPA integration

Run `./check.sh` from this directory with Lean 4.35.0-rc3, Git, and Python 3.
The script materializes the pinned dependencies, builds `WithMetricEPPA`, and
checks that the ordered Ramsey reduction uses only the standard Lean axioms.

This package uses the public `AllThoseEPPA.IntegerMetric.eppa` theorem. The
build applies a tactics-only port to the downloaded AllThoseEPPA checkout to
avoid expensive elaboration of two witness projections on Lean 4.35. The
lockfile supplies the root Groups project's Mathlib revision to both
packages.

`RamseyGroups.finiteOrderedGroupRamsey_of_shortStarReplacement` supplies
metric EPPA and reduces the theorem to replacing a short interior star
in the spherical labelled map.
`RamseyGroups.finiteBoundedMetricsHaveEPPA` is available independently.
