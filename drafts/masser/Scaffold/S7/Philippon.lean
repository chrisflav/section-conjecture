import masser.Scaffold.S6.Bezout

/-!
# S7b. The zero estimate on commutative group varieties

Let `E` be an embedded commutative group variety of dimension `n`, `Σ ∋ 0` a finite
subset and `p` a homogeneous polynomial of degree `≤ D` vanishing on `ι(n • Σ)`
(`n`-fold sums) but not on all of `ι(E)`. Then there is a proper algebraic subgroup `H`
with `card((Σ + H)/H) · deg(H) ≤ c D^(n - dim H)`.

This is Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. SMF
114 (1986), Théorème 2.1 in the case without multiplicities (`T = 0` in his notation),
converted to `PS.deg`/`PS.dim`. It is *not* Masser 1984, Lemma 1: that lemma (from
Masser–Wüstholz, *Zero estimates on group varieties I*, Invent. Math. 64 (1981), and
Invent. Math. 72 (1983), Ch. I, Thm 1) is the progression form, which we do not use.
Complete proof also in Waldschmidt, *Diophantine approximation on linear algebraic groups*
(2000), Thm 5.1 and Ch. 8.
Proof: Hilbert-function induction, intersecting translates `p(x + s)`, `s ∈ Σ`, and
Bézout (S6b); `H` is the stabilizer of a component. Estimated 15–30k lines; the main
risk of the project.
-/

open scoped Pointwise

namespace Masser.ProjGroup

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

theorem zero_estimate :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ D : ℕ, 1 ≤ D → ∀ T : Finset E.G, 0 ∈ T →
      ∀ p : MvPolynomial σ ℂ, (∃ m ≤ D, p.IsHomogeneous m) →
      (∀ x ∈ PS.dim (Set.range E.ι) • (T : Set E.G), MvPolynomial.eval (E.ι x).rep p = 0) →
      (∃ x : E.G, MvPolynomial.eval (E.ι x).rep p ≠ 0) →
      ∃ H : AddSubgroup E.G, E.IsAlgSubgroup H ∧ H ≠ ⊤ ∧
        (((QuotientAddGroup.mk : E.G → E.G ⧸ H) '' (T : Set E.G)).ncard : ℝ) *
            PS.deg (E.ι '' H) ≤
          c * (D : ℝ) ^ (PS.dim (Set.range E.ι) - PS.dim (E.ι '' H)) := by
  sorry

end Masser.ProjGroup