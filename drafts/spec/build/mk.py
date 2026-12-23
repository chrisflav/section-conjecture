import subprocess
W = '/home/christian/.claude/jobs/761fbc8e/tmp/'
S = W + 'drafts/spec/'
src = open(W + 'wt/aw/SectionConjecture/LogBound/Height/Estimates.lean').read()
old_doc_start = src.index('/-- **Open.** Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`,\nspecialization')
old_doc_end = src.index('theorem specialization (π : Projector G p)')
new_doc = '''/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, specialization
at roots of unity. At each level take a place of `ℂ_[p]` over the specialization
of the independent parameters at roots of unity, with values in the algebraic
numbers (Chevalley's extension theorem). By the valuative criterion of properness
it gives a reduction homomorphism on all points, which fixes the constants. The
fixed endomorphisms are given by fixed formulas on fixed charts, so their values
at the projected point have height `O(H)` after reduction
(`exists_specialization`). -/
'''
src = src[:old_doc_start] + new_doc + src[old_doc_end:]
stmt = '''              OAI.NumberTheory.Transcendence.Arith.affineHeight (fun r : s l => g r) ≤
                2 ^ b j := by
  sorry
'''
assert src.count(stmt) == 1
body = '''              OAI.NumberTheory.Transcendence.Arith.affineHeight (fun r : s l => g r) ≤
                2 ^ b j := by
  obtain ⟨N, C, s, hs, b, hb, h⟩ := d.exists_specialization π v
  refine ⟨N, C, s, hs, b, hb, ?_⟩
  filter_upwards [h] with j ⟨σ, hc, hid, hh⟩
  refine ⟨σ.comp (fixedSubgroup _).subtype, fun x => hc x, fun x hx => hid x hx,
    fun i z hz => ?_⟩
  obtain ⟨l, g, hg, ha, hl⟩ := hh i
  exact ⟨l, g, hg.trans (congrArg σ hz.symm), ha, hl⟩
'''
src = src.replace(stmt, body)
imp = 'import SectionConjecture.AbelianVarieties.ChartMap\n'
assert src.count(imp) == 1
src = src.replace(imp, imp + 'import SectionConjecture.LogBound.Height.Specialize\n')
open(S + 'build/Estimates.lean', 'w').write(src)
# combined check file
files = [S + 'repo/RootsOfUnity.lean', S + 'repo/Reduction.lean', S + 'repo/Place.lean',
         S + 'repo/Specialize.lean',
         S + 'build/Estimates.lean']
imports, bodies = ['import SectionConjecture.Valuation.Chevalley'], []
local = {'import SectionConjecture.LogBound.Height.Specialize',
         'import SectionConjecture.LogBound.Height.Place',
         'import SectionConjecture.LogBound.Height.RootsOfUnity',
         'import SectionConjecture.AbelianVarieties.Reduction'}
for f in files:
    body = []
    for l in open(f).read().split('\n'):
        if l.startswith('import '):
            if l not in imports and l not in local:
                imports.append(l)
        else:
            body.append(l)
    bodies.append('\n'.join(body))
open(S + 'build/EstimatesCheck.lean', 'w').write('\n'.join(imports) + '\n' + '\n\n'.join(bodies) + '\n#print axioms SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.specialization\n')
