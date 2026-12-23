import nt.NeronTate
import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# S3b, arithmetic part: Segre identity and the relation bound
-/

open Real OAI.NumberTheory.Transcendence Arith

namespace Masser

variable {K : Type*} [Field K]

lemma Emb.logs_mul_tuple {ι ι' : Type*} [Finite ι] [Finite ι'] (v : Emb K) {x : ι → K}
    {y : ι' → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.logs (fun a : ι × ι' => x a.1 * y a.2) = v.logs x + v.logs y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ⨆ i, v.abv (x i) :=
    (v.abv.pos hi).trans_le (Finite.le_ciSup (fun i => v.abv (x i)) i)
  have h2 : 0 < ⨆ j, v.abv (y j) :=
    (v.abv.pos hj).trans_le (Finite.le_ciSup (fun j => v.abv (y j)) j)
  simp only [Emb.logs]
  rw [iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v.abv x y, Real.log_mul h1.ne' h2.ne']

/-- The Segre identity: the height of the multiplication table is the sum of the
heights. -/
theorem projectiveHeight_mul_tuple [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι ι' : Type*}
    [Finite ι] [Finite ι'] {x : ι → K} {y : ι' → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveHeight (fun a : ι × ι' => x a.1 * y a.2) =
      projectiveHeight x + projectiveHeight y := by
  have fx : (Set.range x).Finite := Set.finite_range x
  have fy : (Set.range y).Finite := Set.finite_range y
  rw [← Emb.mean_logs (Set.finite_range _), ← Emb.mean_logs fx, ← Emb.mean_logs fy,
    ← Emb.mean_add]
  congr 1
  funext v
  exact Emb.logs_mul_tuple v hx hy

/-- Local bound for the value of a homogeneous polynomial. -/
lemma Emb.abv_eval_le {σ : Type*} (v : Emb K) {g : MvPolynomial σ K} {n : ℕ}
    (hg : g.IsHomogeneous n) {W : σ → K} {a b e : ℝ} (hc : ∀ d, v.abv (g.coeff d) ≤ exp a)
    (hW : ∀ i, v.abv (W i) ≤ exp b) (he : (g.support.card : ℝ) ≤ exp e) :
    v.abv (MvPolynomial.eval W g) ≤ exp (v.arch e + (a + n * b)) := by
  rw [MvPolynomial.eval_eq]
  refine v.abv_sum_le_of_card he fun d hd => ?_
  refine v.abv_mul_le (hc d) ?_
  have hn : (n : ℝ) = ∑ i ∈ d.support, (d i : ℝ) := by
    rw [hg.degree_eq_sum_deg_support hd]
    push_cast
    rfl
  rw [hn, Finset.sum_mul]
  exact v.abv_prod_le fun i _ => v.abv_pow_le (hW i) _

/-- The relation bound: if `W i ^ N * T j = G (i, j) (W)` with `G` homogeneous of degree
`N + 1`, then `h(T) ≤ h(W) + C`, with `C` depending only on `G`. -/
theorem exists_projectiveHeight_le_of_rel [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {σ τ : Type*} [Finite σ] [Finite τ] {N : ℕ} {G : σ × τ → MvPolynomial σ K}
    (hG : ∀ k, (G k).IsHomogeneous (N + 1)) :
    ∃ C : ℝ, ∀ (W : σ → K) (T : τ → K), W ≠ 0 → T ≠ 0 →
      (∀ i j, W i ^ N * T j = MvPolynomial.eval W (G (i, j))) →
      projectiveHeight T ≤ projectiveHeight W + C := by
  have : Fintype (σ × τ) := Fintype.ofFinite _
  let c : (σ × τ) × (σ →₀ ℕ) → K := fun a => (G a.1).coeff a.2
  have hc : (Set.range c).Finite := by
    refine (Set.finite_iUnion fun k : σ × τ =>
      (AddMonoidAlgebra.coeff (G k)).finite_range).subset ?_
    rintro _ ⟨⟨k, d⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, d, rfl⟩
  let B : ℝ := 1 + ∑ k, ((G k).support.card : ℝ)
  have hB : 0 < B := by positivity
  refine ⟨log B + projectiveHeight c, fun W T hW hT hrel => ?_⟩
  have fW : (Set.range W).Finite := Set.finite_range W
  have fT : (Set.range T).Finite := Set.finite_range T
  let f : Emb K → ℝ := fun v => v.arch (log B) + (v.logs c + v.logs W)
  have hf : Emb.light f :=
    (Emb.light_arch _).add ((Emb.light_logs hc).add (Emb.light_logs fW))
  have hmean : Emb.mean K f = log B + projectiveHeight c + projectiveHeight W := by
    simp only [f]
    rw [Emb.mean_add, Emb.mean_add, Emb.mean_arch, Emb.mean_logs hc, Emb.mean_logs fW,
      add_assoc]
  rw [show projectiveHeight W + (log B + projectiveHeight c) = Emb.mean K f by
    rw [hmean]; ring]
  refine Emb.projectiveHeight_le fT hT hf fun v j => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hW
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => v.abv (W i))
  have hpos : 0 < ⨆ i, v.abv (W i) :=
    (v.abv.pos hi).trans_le (Finite.le_ciSup (fun i => v.abv (W i)) i)
  have hWi : v.abv (W i₀) = exp (v.logs W) := by
    rw [Emb.logs, ← hi₀, exp_log (hi₀ ▸ hpos)]
  have he : ((G (i₀, j)).support.card : ℝ) ≤ exp (log B) := by
    rw [exp_log hB]
    have := Finset.single_le_sum (f := fun k => ((G k).support.card : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ (i₀, j))
    simp only [B]
    linarith
  have hval := Masser.Emb.abv_eval_le v (hG (i₀, j)) (W := W)
    (fun d => v.abv_le_exp_logs hc ((i₀, j), d)) (v.abv_le_exp_logs fW) he
  rw [← hrel, map_mul, map_pow, hWi, ← exp_nat_mul] at hval
  have : v.arch (log B) + (v.logs c + ↑(N + 1) * v.logs W) =
      ↑N * v.logs W + f v := by
    simp only [f]
    push_cast
    ring
  rw [this, exp_add] at hval
  exact le_of_mul_le_mul_left hval (exp_pos _)

end Masser
