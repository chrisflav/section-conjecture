import masser.Scaffold.S7.Philippon
import masser.Scaffold.S5.Coordinates

/-!
# S7c. Masser's special zero estimate (Masser 1984, §2, Proposition)

Let `E` be a simple embedded abelian variety of dimension `g` with algebraically
independent affine coordinates `fᵢ = ℓᵢ/ℓ₀` (S5b). If a nonzero polynomial `Q(z, x₁, …, x_g)`
of total degree `≤ D` satisfies `Q(s, f(sP)) = 0` (with `ℓ₀(sP) ≠ 0`) for all integers
`0 ≤ s ≤ C D^(g+1)`, then `s₀ P = 0` for some `1 ≤ s₀ ≤ C D^(2g+1)`.

Proof (Masser 1984, pp. 159–160): apply S7b to `G = 𝔾_a × E` (`n = g + 1`, one generator
`γ = (1, P)`), then S7a (Lemma 2), and Lemma 4 (TODO in S7a). Requires the Segre
product `𝔾_a × E` (TODO in S7a). Estimated 2–4k lines on top of S7a/S7b.
-/

namespace Masser

variable {σ : Type} [Fintype σ]

theorem special_zero_estimate (E : ProjGroup σ) (hE : E.IsSimple) (U : Uniformization E)
    (ℓ : Fin (U.g + 1) → σ → ℤ)
    (hℓ : ∀ Q : MvPolynomial (Fin U.g) ℂ, Q ≠ 0 → ∃ x : E.G, PS.lin (ℓ 0) (E.ι x) ≠ 0 ∧
      MvPolynomial.eval (fun i => PS.lin (ℓ i.succ) (E.ι x) / PS.lin (ℓ 0) (E.ι x)) Q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → ∀ (P : E.G) (Q : MvPolynomial (Option (Fin U.g)) ℂ),
      Q ≠ 0 → Q.totalDegree ≤ D →
      (∀ s : ℕ, (s : ℝ) ≤ C * (D : ℝ) ^ (U.g + 1) →
        PS.lin (ℓ 0) (E.ι (s • P)) ≠ 0 ∧
        MvPolynomial.eval (Option.elim · (s : ℂ) fun i =>
          PS.lin (ℓ i.succ) (E.ι (s • P)) / PS.lin (ℓ 0) (E.ι (s • P))) Q = 0) →
      ∃ s₀ : ℕ, 1 ≤ s₀ ∧ (s₀ : ℝ) ≤ C * (D : ℝ) ^ (2 * U.g + 1) ∧ s₀ • P = 0 := by
  sorry

end Masser
