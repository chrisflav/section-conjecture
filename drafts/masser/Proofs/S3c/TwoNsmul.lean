import masser.Scaffold.S3.WeilMachine

/-!
# S3c, milestone M5a: `h(2y) = 3 h(y) + h(-y) + O(1)` from `[2]^* L ≅ L^3 ⊗ [-1]^* L`

* `weilHeight_pull`: the Weil height of the pulled-back sections `f^* s` at `y` is the
  Weil height of `s` at `f(y)`.
* `exists_abs_two_nsmul_le_of_pullback`: the height consequence of `pullback_two`, via the
  Weil height machine (S3b: `exists_abs_weilHeight_sub_le`, `weilHeight_mul`).
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture
open scoped MonObj

namespace Masser

section Pull

variable {k : Type} [Field k] {A : AbVar k} {σ : Type}

/-- Pulling back sections along an endomorphism `f` evaluates them at `f(y)`. -/
theorem weilHeight_pull {K : Type} [Field K] [Algebra k K] [CharZero K]
    (s : σ → A.sch.left.Raw) (f : A.sch ⟶ A.sch) (y : A.Point K) :
    AV.weilHeight (fun i => f.left.rawMap (s i)) y =
      AV.weilHeight s (Additive.ofMul (Additive.toMul y ≫ f)) := by
  simp only [AV.weilHeight, AV.schemePt]
  congr 1
  funext i
  rw [← Scheme.pt.eval_pt]
  rfl

theorem ofMul_comp_two {K : Type} [Field K] [Algebra k K] (y : A.Point K) :
    (Additive.ofMul (Additive.toMul y ≫ (𝟙 A.sch * 𝟙 A.sch)) : A.Point K) = 2 • y := by
  rw [MonObj.comp_mul, Category.comp_id]
  exact (two_nsmul y).symm

theorem ofMul_comp_inv {K : Type} [Field K] [Algebra k K] (y : A.Point K) :
    (Additive.ofMul (Additive.toMul y ≫ (GrpObj.inv : A.sch ⟶ A.sch)) : A.Point K) = -y := by
  rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
  rfl

end Pull

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
  (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

/-- `h(2y) = 3 h(y) + h(-y) + O(1)`, given `[2]^* L ≅ L^3 ⊗ [-1]^* L`. -/
theorem exists_abs_two_nsmul_le_of_pullback (hs : L.Generates s)
    (h2 : (Scheme.Hom.lineMap (𝟙 A.sch * 𝟙 A.sch).left L).Isomorphic
      (L ^ 3 * Scheme.Hom.lineMap (GrpObj.inv : A.sch ⟶ A.sch).left L)) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |AV.weilHeight s (2 • A.map F̄.val y) - 3 * AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  set two : A.sch ⟶ A.sch := 𝟙 A.sch * 𝟙 A.sch
  set inv : A.sch ⟶ A.sch := GrpObj.inv
  have ht := hs.pull two.left
  have hu := ((hs.mul hs).mul hs).mul (hs.pull inv.left)
  have hu' : (L ^ 3 * Scheme.Hom.lineMap inv.left L).Generates
      (fun ij : ((σ × σ) × σ) × σ => s ij.1.1.1 * s ij.1.1.2 * s ij.1.2 *
        inv.left.rawMap (s ij.2)) := by
    rw [pow_three']
    exact hu
  obtain ⟨C, hC⟩ := exists_abs_weilHeight_sub_le A ht hu' h2
  refine ⟨C, fun y => ?_⟩
  set P := A.map F̄.val y
  have e1 : AV.weilHeight (fun i => two.left.rawMap (s i)) P = AV.weilHeight s (2 • P) := by
    rw [weilHeight_pull, ofMul_comp_two]
    rfl
  have e2 : AV.weilHeight (fun ij : ((σ × σ) × σ) × σ => s ij.1.1.1 * s ij.1.1.2 * s ij.1.2 *
      inv.left.rawMap (s ij.2)) P =
      3 * AV.weilHeight s P + AV.weilHeight s (-P) := by
    have m1 := weilHeight_mul A (s := fun ij : (σ × σ) × σ => s ij.1.1 * s ij.1.2 * s ij.2)
      (t := fun i => inv.left.rawMap (s i)) y
    have m2 := weilHeight_mul A (s := fun ij : σ × σ => s ij.1 * s ij.2) (t := s) y
    have m3 := weilHeight_mul A (s := s) (t := s) y
    have m4 := weilHeight_pull (K := ℂ_[p]) s inv P
    rw [ofMul_comp_inv] at m4
    rw [m1, m2, m3, m4]
    ring
  have := hC y
  rw [e1, e2] at this
  have e : AV.weilHeight s (2 • P) - 3 * AV.weilHeight s P - AV.weilHeight s (-P) =
      AV.weilHeight s (2 • P) - (3 * AV.weilHeight s P + AV.weilHeight s (-P)) := by ring
  rw [e]
  exact this

end Masser
