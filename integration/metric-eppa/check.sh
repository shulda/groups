#!/bin/sh
set -eu
cd "$(dirname "$0")"

lake env true

# Work around expensive unfolding of two witness projections on Lean 4.35.
# Only the declared theorem's tactic proof is rewritten.
python3 - <<'PY'
from pathlib import Path

path = Path('.lake/packages/AllThoseEPPA/AllThoseEPPA/FaithfulWitnessCoherence.lean')
source = path.read_text()
theorem = 'theorem faithfulWitnessAutomorphism_eq_of_equivalent'
start = source.index('\n  apply Structure.Automorphism.ext_of_lang_apply\n', source.index(theorem))
start = source.index('\n', start + 1) + 1
end = source.index('    exact\n', start)
replacement = (
    '  · simp only [faithfulWitnessAutomorphism_lang]\n'
    '  · intro x\n'
    '    simp only [faithfulWitnessAutomorphism_apply]\n'
)
if source[start:end] != replacement:
    if not source[start:end].startswith('  · rfl\n  · intro x\n    change\n'):
        raise SystemExit('Unexpected witness coherence proof in pinned AllThoseEPPA checkout')
    path.write_text(source[:start] + replacement + source[end:])
PY

# Cache just the Mathlib imports of the two source trees.
mathlib_imports=$(find ../../Groups .lake/packages/AllThoseEPPA/AllThoseEPPA -name '*.lean' \
    -exec awk '/^(public |meta )?import Mathlib/ { print $NF }' {} + | sort -u)
# Lean module names contain no shell metacharacters or whitespace.
# shellcheck disable=SC2086
lake exe cache get $mathlib_imports
lake build WithMetricEPPA
lake env lean --stdin <<'EOF_LEAN'
import WithMetricEPPA
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let declaration := `RamseyGroups.finiteOrderedGroupRamsey_of_shortStarReplacement
  let axioms ← collectAxioms declaration
  let expected := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all expected.contains do
    throwError "Unexpected axioms in {declaration}: {axioms}"

#print axioms RamseyGroups.finiteOrderedGroupRamsey_of_shortStarReplacement
EOF_LEAN
