"""Build the assembled tree one file at a time in dependency order.

Usage: build.py [MODULE ...]. Without arguments, builds every module whose source or
imports are newer than its .olean. Stops at the first failure.
"""
import os
import re
import subprocess
import sys

T = '/home/christian/.claude/jobs/761fbc8e/tmp'
A = T + '/wt/wip/assembled'
OUT = T + '/olean-asm/assembled'


def mods():
    res = {}
    for root, _, fs in os.walk(A):
        if '/bin' in root or '/check' in root:
            continue
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(root, f)
                m = os.path.relpath(p, A)[:-5]
                deps = re.findall(r'^import assembled\.(\S+)', open(p).read(), re.M)
                res[m] = [d.replace('.', '/') for d in deps]
    return res


def order(ms):
    seen, out = set(), []

    def go(m):
        if m in seen:
            return
        seen.add(m)
        for d in ms[m]:
            go(d)
        out.append(m)
    for m in sorted(ms):
        go(m)
    return out


def stale(m, ms, rebuilt):
    o = os.path.join(OUT, m + '.olean')
    if not os.path.exists(o) or any(d in rebuilt for d in ms[m]):
        return True
    t = os.path.getmtime(o)
    srcs = [os.path.join(A, m + '.lean')] + [os.path.join(OUT, d + '.olean') for d in ms[m]]
    return any(not os.path.exists(x) or os.path.getmtime(x) > t for x in srcs)


def main(targets):
    ms = mods()
    rebuilt = set()
    for m in order(ms):
        if targets and m not in targets:
            continue
        if not targets and not stale(m, ms, rebuilt):
            continue
        log = '/tmp/asm_%s.out' % m.replace('/', '_')
        with open(log, 'w') as f:
            r = subprocess.run([A + '/bin/aslot', os.path.join(A, m + '.lean')],
                               stdout=f, stderr=subprocess.STDOUT)
        rebuilt.add(m)
        txt = open(log).read()
        warn = len(re.findall(r': warning', txt))
        print('%s EXIT %d (%d warnings) %s' % (m, r.returncode, warn, log), flush=True)
        if r.returncode != 0:
            sys.exit(1)


if __name__ == '__main__':
    main(sys.argv[1:])
