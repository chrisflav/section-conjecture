d='/home/christian/.claude/jobs/761fbc8e/tmp/drafts/nt/'
est=open('/home/christian/.claude/jobs/761fbc8e/tmp/wt/aw/SectionConjecture/LogBound/Height/Estimates.lean').read()
chk=open(d+'Check.lean').read()
el=est.split('\n'); i=0
eimps=[]
while el[i].startswith('import') or el[i]=='':
    if el[i].startswith('import') and el[i]!='import SectionConjecture.Standard.NeronTate': eimps.append(el[i])
    i+=1
cl=chk.split('\n'); j=0; cimps=[]
while cl[j].startswith('import') or cl[j]=='':
    if cl[j].startswith('import'): cimps.append(cl[j])
    j+=1
imps=[]
for x in eimps+cimps:
    if x not in imps: imps.append(x)
open(d+'EstimatesCheck.lean','w').write('\n'.join(imps)+'\n\n'+'\n'.join(cl[j:])+'\n\n'+'\n'.join(el[i:]))
