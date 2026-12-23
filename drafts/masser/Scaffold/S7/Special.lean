import masser.Scaffold.S7.Philippon
import masser.Scaffold.S7.Subgroups
import masser.Scaffold.S5.Coordinates

/-!
# S7c. Masser's special zero estimate (Masser 1984, §2, Proposition)

Let `E` be a simple embedded abelian variety of dimension `g` with algebraically
independent affine coordinates `fᵢ = ℓᵢ/ℓ₀` (S5b). If a nonzero polynomial `Q(z, x₁, …, x_g)`
of total degree `≤ D` satisfies `Q(s, f(sP)) = 0` (with `ℓ₀(sP) ≠ 0`) for all integers
`0 ≤ s ≤ C D^(g+1)`, then `s₀ P = 0` for some `1 ≤ s₀ ≤ C D^(2g+1)`.

Proof (replacing Masser 1984, pp. 159–160): apply S7b to `𝔾_a × E` (`ProjGroup.gaProd`,
dimension `g + 1`), with `Σ = {s γ : 0 ≤ s ≤ S₁}`, `γ = (1, P)`, `S₁ ≍ C D^(g+1)`, and the
polynomial `Q` made homogeneous in Segre coordinates. Let `H` be the subgroup given by
S7b. If `π_ℂ(H)` is finite it is `0`, so the `s γ` are distinct modulo `H` and
`S₁ + 1 ≤ c D^(g+1)`, a contradiction for `C` large. Otherwise `H = ℂ × B` with `B` finite
(`eq_prod_of_infinite_fst`), `dim H = 1` and `deg H ≥ #B` (S7a), so
`#{s P mod B} · #B ≤ c D^g`, hence two of `0, …, S₁` give the same `s P` and `s₀ P = 0`
with `s₀ ≤ S₁`. Estimated 2–4k lines.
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