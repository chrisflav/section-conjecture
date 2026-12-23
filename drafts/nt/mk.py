# Combine the repo files into one checkable file (imports hoisted).
import re
d='/home/christian/.claude/jobs/761fbc8e/tmp/drafts/nt/'
r=d+'repo/SectionConjecture/'
order=['AbelianVarieties/NeronTate','Standard/Projective','Standard/WeilHeight',
       'Standard/NeronTateLimit','Standard/Masser','Standard/NeronTate']
imps=[];bodies=[]
for o in order:
    s=open(r+o+'.lean').read()
    lines=s.split('\n')
    i=0
    while i<len(lines) and (lines[i].startswith('import') or lines[i]==''):
        if lines[i].startswith('import') and not lines[i].startswith('import SectionConjecture.Standard') \
           and lines[i]!='import SectionConjecture.AbelianVarieties.NeronTate':
            imps.append(lines[i])
        i+=1
    bodies.append('\n'.join(lines[i:]))
seen=[]
for x in imps:
    if x not in seen: seen.append(x)
out='\n'.join(seen)+'\n\n'+'\n\n'.join(bodies)
open(d+'Check.lean','w').write(out)
