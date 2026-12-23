"""Copy proof and scaffold files into the assembled tree, remapping imports."""
import os
import re
import sys

T = '/home/christian/.claude/jobs/761fbc8e/tmp'
P = T + '/wt/wip/proofs'
S = T + '/drafts/masser/Scaffold'
DP = T + '/drafts/masser/Proofs'
A = T + '/wt/wip/assembled'

# source file -> assembled module (relative path without .lean)
FILES = {
    P + '/S0/Embedded.lean': 'S0/Embedded',
    S + '/S1/Schwarz.lean': 'S1/Schwarz',
    S + '/S1/Interpolation.lean': 'S1/Interpolation',
    S + '/S1/Grid.lean': 'S1/Grid',
    S + '/S2/Liouville.lean': 'S2/Liouville',
    S + '/S2/Siegel.lean': 'S2/Siegel',
    DP + '/S2c.lean': 'S2/PolyHeight',
    P + '/S3a/Projective.lean': 'S3/Projective',
    P + '/S3b/WeilMachine.lean': 'S3/WeilMachine',
    DP + '/S3c/CubeAlgebra.lean': 'S3/Cube/CubeAlgebra',
    DP + '/S3c/BaseChange.lean': 'S3/Cube/BaseChange',
    P + '/S3c/Bridge.lean': 'S3/Cube/Bridge',
    P + '/S3c/Descent.lean': 'S3/Cube/Descent',
    P + '/S3c/Product.lean': 'S3/Cube/Product',
    P + '/S3c/PullbackTwo.lean': 'S3/Cube/PullbackTwo',
    P + '/S3c/Parallelogram.lean': 'S3/Cube/Parallelogram',
    P + '/S3c/Cube.lean': 'S3/Cube',
    DP + '/S3d.lean': 'S3/TateLimit',
    P + '/S3e/NeronTate.lean': 'S3/NeronTate',
    DP + '/S4b.lean': 'S4/Box',
    P + '/S4/Periodic.lean': 'S4/GEq/Periodic',
    P + '/S4/Cauchy.lean': 'S4/GEq/Cauchy',
    P + '/S4/Upper.lean': 'S4/GEq/Upper',
    P + '/S4/Fiber.lean': 'S4/GEq/Fiber',
    P + '/S4/Lower.lean': 'S4/GEq/Lower',
    P + '/S4/Analytic.lean': 'S4/GEq/Analytic',
    P + '/S4/GEq.lean': 'S4/GEq',
    P + '/S5b/Ideal.lean': 'S5/Coordinates/Ideal',
    P + '/S5b/Coords.lean': 'S5/Coordinates/Coords',
    DP + '/S5a.lean': 'S5/Products',
    P + '/S6b/DimThm.lean': 'S6/Bezout/DimThm',
    P + '/S6b/Bezout.lean': 'S6/Bezout',
    P + '/S7b/Translate.lean': 'S7/Philippon/Translate',
    P + '/S7b/Hilbert.lean': 'S7/Philippon/Hilbert',
    P + '/S7b/Components.lean': 'S7/Philippon/Components',
    P + '/S7b/ZeroEstimate.lean': 'S7/Philippon',
    P + '/S7/Subgroups.lean': 'S7/Subgroups/Basic',
    P + '/S7/Elimination.lean': 'S7/Subgroups/Elimination',
    P + '/S7/Rigidity.lean': 'S7/Subgroups',
    P + '/S7c/Segre.lean': 'S7/Special/Segre',
    P + '/S7c/Dim.lean': 'S7/Special/Dim',
    P + '/S7c/Special.lean': 'S7/Special',
    P + '/S8b/HeightMap.lean': 'S8/Poincare/HeightMap',
    P + '/S8b/Restrict.lean': 'S8/Poincare/Restrict',
    P + '/S8b/Unif.lean': 'S8/Poincare/Unif',
    P + '/S8b/Bridge.lean': 'S8/Poincare/Bridge',
    P + '/S8b/Defined.lean': 'S8/Poincare/Defined',
    P + '/S8b/Decomp.lean': 'S8/Poincare/Decomp',
    P + '/S8b/Poincare.lean': 'S8/Poincare/Poincare',
    P + '/S8b/RegularGalois.lean': 'S8/Poincare/Regular/Galois',
    P + '/S8b/RegularRational.lean': 'S8/Poincare/Regular/Rational',
    P + '/S8b/RegularGeneric.lean': 'S8/Poincare/Regular/Generic',
    P + '/S8b/RegularDense.lean': 'S8/Poincare/Regular/Dense',
    P + '/S8b/RegularMain.lean': 'S8/Poincare/Regular/Main',
    P + '/S8b/RegularSystem.lean': 'S8/Poincare/Regular/System',
    P + '/S8c/Embedded.lean': 'S8/General/Embedded',
    S + '/S9/Final.lean': 'S9/Final',
}
for n in ['Monomial', 'Noether', 'Graded', 'Field', 'Vandermonde', 'Trunc', 'Specialize',
          'Chardin', 'Lower', 'Bounds', 'HilbertPoly', 'Growth']:
    FILES[P + '/S6a/' + n + '.lean'] = 'S6/Hilbert/' + n
FILES[P + '/S6a/Hilbert.lean'] = 'S6/Hilbert'
for n in ['Heights', 'Points', 'Arith', 'Denominator', 'Siegel', 'Liouville', 'Extrapolation',
          'Vanishing', 'Geometry', 'Numerics', 'Reduce', 'Main']:
    FILES[P + '/S8a/' + n + '.lean'] = 'S8/Core/' + n
for n in ['Irreducible', 'Model', 'Laws', 'Assembly']:
    FILES[P + '/S9a/' + n + '.lean'] = 'S9/Bridge/' + n
FILES[P + '/S9a/Final.lean'] = 'S9/Bridge'

IMPORTS = {}
for src, mod in FILES.items():
    if src.startswith(P):
        IMPORTS['proofs.' + src[len(P) + 1:-5].replace('/', '.')] = mod
    elif src.startswith(DP):
        IMPORTS['masser.Proofs.' + src[len(DP) + 1:-5].replace('/', '.')] = mod
for root, _, fs in os.walk(S):
    for f in fs:
        rel = os.path.relpath(os.path.join(root, f), S)[:-5]
        IMPORTS['masser.Scaffold.' + rel.replace('/', '.')] = rel
IMPORTS['proofs.S0.API'] = 'S0/Embedded'
IMPORTS['proofs.S3c.BridgeInterface'] = 'S3/Cube/Bridge'

# per-module overrides of imports
OVERRIDE = {
    # the imports of scaffold S8/Core, without the module itself (edited by hand)
    'S8/Core/Reduce': {'masser.Scaffold.S8.Core': 'S7/Special'},
    'S8/Poincare/Restrict': {'masser.Scaffold.S8.Poincare': 'S8/Poincare/Defs'},
    'S8/Poincare/Poincare': {'masser.Scaffold.S8.Poincare': 'S8/Poincare/Defs'},
    'S8/Poincare/Regular/Galois': {'masser.Scaffold.S8.Poincare': 'S8/Poincare/Defs'},
}


def convert(text, mod):
    ov = OVERRIDE.get(mod, {})
    out = []
    for line in text.split('\n'):
        m = re.match(r'^import (\S+)\s*$', line)
        if m and (m.group(1) in ov or m.group(1) in IMPORTS):
            tgt = ov.get(m.group(1), IMPORTS.get(m.group(1)))
            line = 'import assembled.' + tgt.replace('/', '.')
        out.append(line.rstrip())
    res = '\n'.join(out).rstrip('\n') + '\n'
    # drop duplicate imports
    seen, lines = set(), []
    for line in res.split('\n'):
        if line.startswith('import '):
            if line in seen:
                continue
            seen.add(line)
        lines.append(line)
    return '\n'.join(lines)


# modules edited by hand after the first copy; only regenerated when named explicitly
MANUAL = {'S9/Bridge'}


def main(mods):
    for src, mod in FILES.items():
        if (mods and mod not in mods) or (not mods and mod in MANUAL):
            continue
        dst = os.path.join(A, mod + '.lean')
        if os.path.exists(dst) and not FORCE:
            continue
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(src) as f:
            text = f.read()
        with open(dst, 'w') as f:
            f.write(convert(text, mod))
        print(mod)


# The copies are edited after assembly (bin/dedup.py and fixes by hand), so existing
# files are only overwritten with --force.
FORCE = '--force' in sys.argv

if __name__ == '__main__':
    main([m for m in sys.argv[1:] if m != '--force'])
