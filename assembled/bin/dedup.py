"""Remove duplicated helpers from the assembled copies, in place.

For each module: the declarations to drop, then identifier renames applied to the listed
modules (an occurrence is renamed when it is not preceded by a letter, digit, `.` or `'`;
an optional namespace prefix in `qual` is replaced as well).
"""
import re
import subprocess

A = '/home/christian/.claude/jobs/761fbc8e/tmp/wt/wip/assembled'

S0_SCALING = ['eval_mul_of_isWeightedHomogeneous', 'eval_smul_of_isHomogeneous', 'bipow',
              'eval_sumElim_smul']
S5_IDEAL = ['vanishingIdeal', 'mem_vanishing', 'mem_vanishingIdeal_of_isHomogeneous',
            'hilbertFn_eq_hf', 'isHomogeneous_vanishingIdeal', 'mem_zeroLocus_singleton',
            'isClosed_zeroLocus_singleton', 'exists_rep_ne_zero', 'X_notMem_vanishingIdeal',
            'eval_eq_zero_of_mul', 'isPrime_vanishingIdeal']
S5_DROP = S5_IDEAL + ['eval_eq_zero_of_mem']

S6B = ['hilbertFn_mono', 'hilbertFn_empty', 'hilbertFn_union_le', 'dim_mono', 'deg_nonneg']

# (module, declarations to drop)
DROP = [
    ('S7/Subgroups/Basic', [n + "'" for n in S0_SCALING] +
     ["rep_ne_zero'", "mk_rep'", "mk_eq_mk_iff'", "exists_rep_eq_smul'",
      "isOpen_setOf_eval_ne_zero'", "isClosed_setOf_eval_eq_zero'"]),
    ('S8/Core/Points', ['eval_mul_of_isWeightedHomogeneous', 'bipow', 'eval_sumElim_smul',
                        'rep_ne_zero', 'mk_eq_mk_iff', 'exists_rep_eq_smul']),
    ('S5/Coordinates/Ideal', S5_DROP),
    ('S7/Philippon/Hilbert', ['mem_vanishing', 'vanishing_anti'] + S6B),
    ('S9/Bridge/Model', ["eval_smul_of_isHomogeneous'", 'ps_mk_eq_mk_iff', 'ps_mk_rep',
                         'ps_rep_ne_zero', 'ps_exists_rep_eq_smul', 'ps_eval_rep_eq_zero_iff',
                         'ps_isOpen', 'ps_isClosed_zeroLocus']),
    ('S9/Bridge/Assembly', ['eval_mul_of_isWeightedHomogeneous', 'bipow', "eval_sumElim_smul'",
                            'projectiveHeight_mul_le_of_isAlgebraic',
                            'toRingHom_pt_schemePt']),
    ('S9/Bridge', ['weilHeight_map']),
]

S7 = ['S8/Poincare/Regular/Generic', 'S8/Poincare/Regular/System', 'S4/GEq/Periodic', 'S4/GEq/Upper', 'S4/GEq/Lower', 'S4/GEq/Analytic', 'S4/GEq', 'S7/Subgroups/Basic', 'S7/Subgroups/Elimination', 'S7/Subgroups',
      'S7/Philippon/Translate', 'S7/Philippon/Hilbert', 'S7/Philippon/Components',
      'S7/Philippon', 'S7/Special/Segre', 'S7/Special/Dim', 'S7/Special']
S8 = ['S8/Core/' + n for n in ['Heights', 'Points', 'Arith', 'Denominator', 'Siegel',
                               'Liouville', 'Extrapolation', 'Vanishing', 'Geometry',
                               'Numerics', 'Reduce', 'Main']]
S8 += ['S8/Poincare/' + n for n in ['HeightMap', 'Restrict', 'Unif', 'Bridge', 'Defined',
                                  'Decomp', 'Poincare']] + ['S8/General/Embedded']
S8 += ['S8/Poincare/Regular/' + n for n in ['Galois', 'Rational', 'Generic', 'Dense', 'Main',
                                          'System']]
S9 = ['S9/Bridge/Model', 'S9/Bridge/Laws', 'S9/Bridge/Assembly', 'S9/Bridge']

# (modules, old, new, qualifiers that are dropped)
RENAME = [(['S7/Subgroups/Basic', 'S7/Subgroups'], n + "'", n, []) for n in S0_SCALING + ['mk_rep', 'mk_eq_mk_iff',
                                                                   'rep_ne_zero',
                                                                   'exists_rep_eq_smul']]
RENAME += [(['S7/Subgroups/Basic', 'S7/Subgroups'], n + "'", 'PS.' + n, [])
           for n in ['isOpen_setOf_eval_ne_zero', 'isClosed_setOf_eval_eq_zero']]
RENAME += [(S8, n, 'PS.' + n, ['S8a.', 'PS.'])
           for n in ['rep_ne_zero', 'mk_eq_mk_iff', 'exists_rep_eq_smul']]
RENAME += [(S8, n, n, ['S8a.']) for n in S0_SCALING]
RENAME += [(['S5/Coordinates/Ideal', 'S5/Coordinates/Coords', 'S4/GEq/Lower',
              'S8/Poincare/Regular/Generic'], n, 'PS.' + n,
             ['S5b.', 'PS.'])
           for n in S5_IDEAL]
RENAME += [(['S5/Coordinates/Ideal', 'S5/Coordinates/Coords', 'S4/GEq/Lower',
              'S8/Poincare/Regular/Generic'], 'eval_eq_zero_of_mem',
            'PS.eval_eq_zero_of_mem_vanishingIdeal', ['S5b.'])]
RENAME += [(S7, n, 'PS.' + n, ['S7b.', 'PS.']) for n in ['mem_vanishing', 'vanishing_anti']]
RENAME += [(S7, n, 'S6b.' + n, ['S7b.', 'S6b.']) for n in S6B]
RENAME += [(S9, old, new, []) for old, new in [
    ("eval_smul_of_isHomogeneous'", 'eval_smul_of_isHomogeneous'),
    ('ps_mk_eq_mk_iff', 'PS.mk_eq_mk_iff'), ('ps_mk_rep', 'PS.mk_rep'),
    ('ps_rep_ne_zero', 'PS.rep_ne_zero'), ('ps_exists_rep_eq_smul', 'PS.exists_rep_eq_smul'),
    ('ps_eval_rep_eq_zero_iff', 'PS.eval_rep_eq_zero_iff'),
    ('ps_isOpen', 'PS.isOpen_setOf_eval_ne_zero'),
    ('ps_isClosed_zeroLocus', 'PS.isClosed_zeroLocus'),
    ("eval_sumElim_smul'", 'eval_sumElim_smul')]]


def path(m):
    return '%s/%s.lean' % (A, m)


def main():
    for m, names in DROP:
        text = open(path(m)).read()
        names = [n for n in names if re.search(
            r'^(?:noncomputable )?(?:theorem|lemma|def) ' + re.escape(n) + r'[\s:({\[]',
            text, re.M)]
        if names:
            subprocess.run(['python3', A + '/bin/dropdecl.py', path(m)] + names, check=True)
    for mods, old, new, quals in RENAME:
        q = '(?:' + '|'.join(re.escape(x) for x in quals) + ')?' if quals else ''
        # a primed copy renamed to the unprimed name also covers dot notation `x.name'`
        lb = r"(?<![\w'])" if new == old.rstrip("'") else r"(?<![\w.'])"
        pat = re.compile(lb + q + re.escape(old) + r"(?![\w'])")
        for m in mods:
            text = open(path(m)).read()
            # leave declaration headers alone
            out = []
            for line in text.split('\n'):
                if re.match(r'^(?:noncomputable )?(?:theorem|lemma|def) ', line):
                    head, sep, rest = line.partition(' ' if not line.startswith('nonc') else
                                                     ' ')
                    name_end = re.match(r'^(?:noncomputable )?(?:theorem|lemma|def) \S+',
                                        line).end()
                    out.append(line[:name_end] + pat.sub(new, line[name_end:]))
                else:
                    out.append(pat.sub(new, line))
            if '\n'.join(out) != text:
                open(path(m), 'w').write('\n'.join(out))


main()
