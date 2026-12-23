import sys
# usage: combine.py out.lean in1.lean in2.lean ...  (hoists imports, keeps order)
out = sys.argv[1]
imports, bodies = [], []
for f in sys.argv[2:]:
    lines = open(f).read().split('\n')
    body = []
    for l in lines:
        if l.startswith('import '):
            if l not in imports:
                imports.append(l)
        else:
            body.append(l)
    bodies.append('\n'.join(body))
open(out, 'w').write('\n'.join(imports) + '\n' + '\n\n'.join(bodies))
