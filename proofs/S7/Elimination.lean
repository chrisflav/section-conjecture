import proofs.S0.API
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The main theorem of elimination theory

For forms `f_i(x, y)`, homogeneous in `x`, the set of parameters `y` for which the `f_i(·, y)`
have a common nonzero zero is cut out by polynomials in `y`
(`MvPolynomial.exists_elim`); if the `f_i` are also homogeneous in `y`, this set is
Zariski closed in projective space (`Masser.PS.isClosed_elim`).

Proof: by the Nullstellensatz, the `f_i(·, y)` have no common nonzero zero if and only if
for some `N` every monomial of degree `N` lies in the ideal they generate, that is, if the
vectors `x^ν f_i(·, y)` span the forms of degree `N`. This is the nonvanishing of some
maximal minor of a matrix whose entries are polynomials in `y`.
-/

open MvPolynomial Finset

namespace Masser.Elim

section Span

variable {τ : Type*} {C ρ : Type*} [Fintype C] [Fintype ρ] [DecidableEq ρ]

/-- A family of vectors in `ρ → ℂ` depending polynomially on `y` spans everything if and only if
some maximal minor does not vanish at `y`. -/
theorem exists_minors (A : C → ρ → MvPolynomial τ ℂ) :
    ∃ Q : Set (MvPolynomial τ ℂ), ∀ y : τ → ℂ,
      Submodule.span ℂ (Set.range fun c r => eval y (A c r)) = ⊤ ↔
        ∃ q ∈ Q, eval y q ≠ 0 := by
  refine ⟨Set.range fun g : ρ → C => (Matrix.of fun r r' => A (g r') r).det, fun y => ?_⟩
  set v : C → ρ → ℂ := fun c r => eval y (A c r)
  have hdet : ∀ g : ρ → C, eval y (Matrix.of fun r r' => A (g r') r).det =
      (Matrix.of fun r r' => v (g r') r).det := by
    intro g
    rw [← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
    rfl
  constructor
  · intro h
    obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range v)
    rw [hspan, h] at *
    have hcard : Module.finrank ℂ (Submodule.span ℂ s) = Fintype.card ρ := by
      rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hfin : s.Finite := hli.setFinite
    have := hfin.fintype
    have hcs : Fintype.card s = Fintype.card ρ := by
      rw [← hcard, finrank_span_set_eq_card hli, Set.toFinset_card]
    obtain ⟨e⟩ : Nonempty (ρ ≃ s) := Fintype.card_eq.mp hcs.symm
    have hpre : ∀ r, ∃ c, v c = (e r).1 := fun r => hs (e r).2
    choose g hg using hpre
    refine ⟨_, ⟨g, rfl⟩, ?_⟩
    rw [hdet]
    have hli' : LinearIndependent ℂ (fun r => (Matrix.of fun r r' => v (g r') r)ᵀ r) := by
      have : (fun r => (Matrix.of fun r r' => v (g r') r)ᵀ r) = fun r => ((e r : s) : ρ → ℂ) := by
        funext r
        ext r'
        simp [hg]
      rw [this]
      exact hli.comp _ e.injective
    exact (Matrix.linearIndependent_cols_iff_isUnit.mp hli').ne_zero
  · rintro ⟨_, ⟨g, rfl⟩, hq⟩
    rw [hdet] at hq
    have hu : IsUnit (Matrix.of fun r r' => v (g r') r) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Ne.isUnit hq)
    have hli := Matrix.linearIndependent_cols_iff_isUnit.mpr hu
    have htop : Submodule.span ℂ (Set.range fun r => (Matrix.of fun r r' => v (g r') r)ᵀ r) =
        ⊤ := hli.span_eq_top_of_card_eq_finrank (by
          rw [Module.finrank_fintype_fun_eq_card])
    refine eq_top_iff.mpr (htop ▸ Submodule.span_mono ?_)
    rintro _ ⟨r, rfl⟩
    exact ⟨g r, by funext r'; simp⟩

end Span

end Masser.Elim
