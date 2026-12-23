import proofs.S7.Subgroups

/-!
# Hilbert functions of finite unions of lines in `𝔾_a × E`

For a finite set `T ⊆ E`, the set `S = ℂ × T` (in Segre coordinates) satisfies
`#T (ν + 1 - (#T - 1)) ≤ H_S(ν) ≤ #T (ν + 1)`, hence `dim S = 1` and `deg S = #T`.
-/

open MvPolynomial Polynomial Finset Filter

namespace Masser.ProjGroup

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

/-- The parametrization `z ↦ (1, z) ⊗ u` as polynomials in `z`. -/
noncomputable def lineG (u : σ → ℂ) (k : Fin 2 × σ) : ℂ[X] :=
  if k.1 = 0 then Polynomial.C (u k.2) else Polynomial.C (u k.2) * Polynomial.X

omit [Fintype σ] in
theorem eval_aeval_lineG (u : σ → ℂ) (z : ℂ) (p : MvPolynomial (Fin 2 × σ) ℂ) :
    (MvPolynomial.aeval (lineG u) p).eval z = MvPolynomial.eval (segre z u) p := by
  rw [MvPolynomial.aeval_def]
  show Polynomial.evalRingHom z (MvPolynomial.eval₂ (algebraMap ℂ ℂ[X]) (lineG u) p) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r
    simp
  · funext k
    rcases k with ⟨k, i⟩
    fin_cases k
    · simp [lineG, segre]
    · simp [lineG, segre]
      ring

omit [Fintype σ] in
theorem natDegree_aeval_lineG_le (u : σ → ℂ) {ν : ℕ} {p : MvPolynomial (Fin 2 × σ) ℂ}
    (hp : p.IsHomogeneous ν) : (MvPolynomial.aeval (lineG u) p).natDegree ≤ ν := by
  rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hdeg : ∑ k ∈ d.support, d k = ν := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← hdeg]
  refine Finset.sum_le_sum fun k _ => (Polynomial.natDegree_pow_le).trans ?_
  have h1 : (lineG u k).natDegree ≤ 1 := by
    unfold lineG
    split_ifs
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  nlinarith

end Masser.ProjGroup
