import OAI.NumberTheory.ShaAV.Statement.AbVar
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# S3a. Abelian varieties are projective

Final target `SectionConjecture.Standard.AbVar.isProjective` (same statement).

Proof sketch (Mumford, *Abelian Varieties*, §6, Application 1, p. 60; Milne, *Abelian
Varieties*, Thm 7.1): take an affine open `U ∋ 0` with complement a divisor `D`; the
theorem of the square (S3c) shows `L = O(D + [-1]^*D)` has finite stabiliser
`K(L)`, hence `L^3` is very ample (Lefschetz–Mumford argument with the theorem of the
square and separation of points/tangent vectors). Needs: Weil divisors on smooth
varieties, `O(D)`, and the theorem of the square. Estimated 10–20k lines.
-/

open CategoryTheory AlgebraicGeometry SAV

namespace Masser

theorem AbVar.isProjective {k : Type} [Field k] (A : AbVar k) : IsProjective A.sch.hom := by
  sorry

end Masser
