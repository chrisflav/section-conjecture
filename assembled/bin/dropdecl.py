"""dropdecl.py FILE NAME...: delete the declarations NAME (with their doc comments)."""
import re
import sys


def drop(lines, name):
    pat = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:noncomputable )?'
                     r'(?:theorem|lemma|def|abbrev) ' + re.escape(name) + r'[\s:({\[]')
    idx = [i for i, l in enumerate(lines) if pat.match(l)]
    if len(idx) != 1:
        sys.exit('%s: %d matches' % (name, len(idx)))
    i = idx[0]
    s = i
    # attached doc comment / attributes / `open ... in` lines directly above
    while s > 0 and lines[s - 1].strip() and not lines[s - 1].startswith((' ', '\t')) or \
            (s > 0 and lines[s - 1].startswith(' ') and '/--' in ''.join(lines[max(0, s - 6):s])
             and not lines[s - 1].strip() == ''):
        if lines[s - 1].strip() == '' or s - 1 < 0:
            break
        prev = lines[s - 1]
        if prev.startswith(('/--', 'open ', '@[', 'set_option ')) or prev.startswith(' ') \
                or prev.rstrip().endswith('-/'):
            s -= 1
        else:
            break
    e = i + 1
    while e < len(lines) and (lines[e].startswith((' ', '\t')) or lines[e].strip() == ''):
        if lines[e].strip() == '' and (e + 1 >= len(lines) or
                                       not lines[e + 1].startswith((' ', '\t'))):
            break
        e += 1
    # remove one following blank line
    if e < len(lines) and lines[e].strip() == '':
        e += 1
    return lines[:s] + lines[e:]


def main():
    f = sys.argv[1]
    lines = open(f).read().split('\n')
    for n in sys.argv[2:]:
        lines = drop(lines, n)
    open(f, 'w').write('\n'.join(lines))


main()
