"""Write signature check files for the scaffold and the assembled tree."""
import os
import re

T = '/home/christian/.claude/jobs/761fbc8e/tmp'
S = T + '/drafts/masser/Scaffold'
A = T + '/wt/wip/assembled'
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:noncomputable )?'
                  r'(theorem|lemma|def|abbrev|structure|instance|class)\s+([^\s(:{\[]+)')


def names(path):
    ns, res, cmt = [], [], False
    for line in open(path):
        if cmt:
            cmt = '-/' not in line
            continue
        if line.lstrip().startswith('/-') and '-/' not in line:
            cmt = True
            continue
        m = re.match(r'^namespace (\S+)', line)
        if m:
            ns.append(m.group(1))
            continue
        m = re.match(r'^end (\S+)', line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
            continue
        m = DECL.match(line)
        if m and m.group(1) != 'instance':
            n = m.group(2)
            full = n[len('_root_.'):] if n.startswith('_root_.') else '.'.join(ns + [n])
            res.append((m.group(1), full))
    return res


def main():
    mods, checks = [], []
    for root, _, fs in sorted(os.walk(S)):
        for f in sorted(fs):
            p = os.path.join(root, f)
            rel = os.path.relpath(p, S)[:-5].replace('/', '.')
            mods.append(rel)
            for kind, n in names(p):
                checks.append('#check @' + n)
                if kind in ('def', 'abbrev', 'structure'):
                    checks.append('#print ' + n)
    os.makedirs(A + '/check', exist_ok=True)
    body = '\n'.join(checks) + '\n'
    with open(A + '/check/ScaffoldSigs.lean', 'w') as f:
        f.write(''.join('import masser.Scaffold.%s\n' % m for m in mods) + '\n' + body)
    with open(A + '/check/AssembledSigs.lean', 'w') as f:
        # `Uniformization.g_eq` is declared after its proof, in `assembled.S4.GEq`
        f.write(''.join('import assembled.%s\n' % m for m in mods + ['S4.GEq']) + '\n' + body)


main()


def axioms():
    lines = open(A + '/check/AssembledSigs.lean').read().split('\n')
    imps = [l for l in lines if l.startswith('import')]
    names = [l.split('@')[1] for l in lines if l.startswith('#check @')]
    with open(A + '/check/Axioms.lean', 'w') as f:
        f.write('\n'.join(imps) + '\n\n' + '\n'.join('#print axioms ' + n for n in names) + '\n')


axioms()
