"""Audit the shared declarations against the exact pinned Paper I checkout."""
from pathlib import Path
import json
import subprocess
import os
import sys
root = Path(__file__).resolve().parents[1]
dep = root / '.lake/packages/OrdinaryDesigns'
m = json.loads((root / 'lake-manifest.json').read_text())
pin = next(p['rev'] for p in m['packages'] if p['name'] == 'OrdinaryDesigns')
name = 'OrdinaryDesigns/Shared.lean'
shared = subprocess.check_output(['git','-C',str(dep),'show',pin+':'+name],text=True)
if (dep / name).read_text() != shared:
    raise SystemExit('Modified shared dependency')
s = (root / 'ResolvableDesigns/Resolutions.lean').read_text()
expected = shared.replace("module\n","module\n\npublic import Mathlib.Analysis.SpecialFunctions.Pow.Real\n",1)
# Elaborate delta with the exact instance from the shared module, even under Pow.Real.
expected = expected.replace("(univ : Family n j).sup fun U => degree G U.val", """@Finset.sup ℕ (Face n j)
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot univ (fun U => degree G U.val)""")
expected += '\n' + s[s.index('namespace Designs.Resolvable'):s.index('/-- Paper II, Section 2.2. Membership')]
a = (root / 'ResolvableDesigns/Application.lean').read_text()
expected += a[a.index('/-- Paper II (1.4)'):a.index('/-- At strength ≥ 2, supply')]
prop = (root / 'ResolvableDesigns/Proposition.lean').read_text()
expected += prop[prop.index("/-- Paper II, Proposition 2"):prop.index("theorem many_of_count")]
main = (root / 'ResolvableDesigns/Schedule.lean').read_text()
expected += main[main.index("/-- The resolution count"):main.index("theorem to_goal")]
def part(name, start, stop):
    src = (root / 'ResolvableDesigns' / (name + '.lean')).read_text()
    i = src.index(start)
    return src[i:src.index(stop,i)]

expected += 'open Filter Topology Real\n\n'
expected += part("Binomial", "/-- The probability of a particular", "def byRank")
expected += part("Binomial", "/-- With the flag set", "variable {γ")
expected += part("Window", "/-- Probability of fewer", "def RowApproximation")
expected += part("Scales", "def logRows", "theorem rows_grow")
expected += part("ThresholdScale", "def scale", "theorem log_count_ratio")
expected += part("Threshold", "/-- On the complete host", "theorem pr_increasing")
expected += part("CorollaryThree", "/-- The threshold assertion", "theorem sharp_of_window")
expected += """theorem propositionTwo : PropositionTwo := by
  sorry

theorem theoremOne : Prescribing → ResolvableMain := by
  sorry

theorem corollaryThree : ResolvableMain → Window ∧ SharpThreshold := by
  sorry

end
end Designs.Resolvable
"""
path = root / "ResolvableChallenge.lean"
if sys.argv[1:] == ["--write"]:
    path.write_text(expected)
if path.read_text() != expected:
    raise SystemExit('ResolvableChallenge differs from the definitions. Inspect before regenerating.')

# When invoked via lake env, check which source files the verifier will see.
if 'LEAN_SRC_PATH' in os.environ:
    paths = os.environ['LEAN_SRC_PATH'].split(os.pathsep)
    config = json.loads((root / 'comparator.json').read_text())
    for key in ['challenge_module', 'solution_module']:
        source = config[key].replace('.', '/') + '.lean'
        found = next((Path(base) / source for base in paths if (Path(base) / source).is_file()), None)
        if found is None or found.is_symlink() or found.resolve() != root / source:
            raise SystemExit(f'{source} is missing or shadowed by another package')
        print(f'Resolved {source} in this project')
