import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# S8a. The parameters of Masser's §4 and the final inequality

With one copy of the variables (`t = 1`) we take, for a degree bound `D`,
`L' = D⁶` (the degree of the auxiliary polynomial in each variable), `S₀ = D¹⁰` (the
number of zeros imposed by Siegel's lemma) and `S = K₇ (g + 2)^(g+1) D^(6(g+1))` (the
number of zeros required by the special zero estimate). The extrapolation radius is
`R = c² S² D`. All the other quantities of the proof (the height of the points, the size
`X` of the coefficients, the Liouville bound) are then `O(D⁹)`, so the inequality that
gives the contradiction in Masser's Lemma 15, `(… = O(D⁹)) < S₀ = D¹⁰`, holds for large `D`.
-/

open Real

namespace Masser.S8a.Num

noncomputable section

/-- The constants of the proof. -/
structure Consts where
  g : ℕ
  d₀ : ℕ
  K₇ : ℕ
  N : ℕ
  c : ℝ
  CS : ℝ
  h₁ : ℝ
  cθ : ℝ
  cb : ℝ
  A : ℝ
  c₀ : ℝ

namespace Consts

variable (k : Consts)

/-- Admissible constants. -/
structure Ok : Prop where
  g : 1 ≤ k.g
  d₀ : 1 ≤ k.d₀
  K₇ : 1 ≤ k.K₇
  N : 1 ≤ k.N
  c : 2 ≤ k.c
  CS : 0 < k.CS
  h₁ : 0 ≤ k.h₁
  cθ : 0 ≤ k.cθ
  A : 1 ≤ k.A
  c₀ : 0 ≤ k.c₀

def Lp (D : ℕ) : ℕ := D ^ 6

def S₀ (D : ℕ) : ℕ := D ^ 10

def Sn (D : ℕ) : ℕ := k.K₇ * (k.g + 2) ^ (k.g + 1) * D ^ (6 * (k.g + 1))

def R (D : ℕ) : ℝ := k.c ^ 2 * (k.Sn D : ℝ) ^ 2 * D

def Hy (D : ℕ) : ℝ := log (k.Sn D) + 2 * k.g * k.h₁

def X (D : ℕ) : ℝ :=
  k.CS * (log ((Lp D + 1) ^ (k.g + 1) : ℕ) + (k.d₀ * D : ℕ) * ((k.g + 1) * Lp D * k.Hy D) + 1)

def rW (D : ℕ) : ℝ := 3 + (k.d₀ * D : ℕ) + (k.h₁ + k.N * k.c₀)

def cL (D : ℕ) : ℝ := 3 + (k.d₀ * D : ℕ) + k.Hy D

def Gθ : ℝ := exp (k.cθ * (1 + k.cb ^ 2))

def G : ℝ := k.N * k.A * k.Gθ

/-- The left side of the final inequality. -/
def lhs (D : ℕ) : ℝ :=
  ((Lp D : ℝ) + 1) * log (k.R D) + log ((Lp D + 1) ^ (k.g + 1) : ℕ) + k.X D +
    k.g * Lp D * log k.G + k.g * Lp D * (k.cθ * (1 + k.cb ^ 2) + 2 * k.rW D ^ 2) +
    k.cL D * ((k.g + 1) * (k.g + 1) * Lp D + k.X D + (k.g + 1) * Lp D * k.cL D)

variable {k}

theorem one_le_Gθ (hk : k.Ok) : 1 ≤ k.Gθ :=
  one_le_exp (mul_nonneg hk.cθ (by positivity))

theorem one_le_G (hk : k.Ok) : 1 ≤ k.G := by
  have hN : (1 : ℝ) ≤ k.N := by exact_mod_cast hk.N
  have h := mul_le_mul hN hk.A zero_le_one (by linarith)
  have := mul_le_mul h (one_le_Gθ hk) zero_le_one (by nlinarith)
  simpa [G] using this

theorem one_le_Sn (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ k.Sn D := by
  unfold Sn
  have h1 : 1 ≤ (k.g + 2) ^ (k.g + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ D ^ (6 * (k.g + 1)) := Nat.one_le_pow _ _ hD
  have := Nat.mul_le_mul (Nat.mul_le_mul hk.K₇ h1) h2
  simpa using this

theorem S₀_le_Sn (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : S₀ D ≤ k.Sn D := by
  unfold S₀ Sn
  have h1 : D ^ 10 ≤ D ^ (6 * (k.g + 1)) :=
    Nat.pow_le_pow_right hD (by have := hk.g; omega)
  have h2 : 1 ≤ k.K₇ * (k.g + 2) ^ (k.g + 1) :=
    Nat.mul_le_mul hk.K₇ (Nat.one_le_pow _ _ (by omega)) |>.trans_eq' (by ring)
  calc D ^ 10 ≤ 1 * D ^ (6 * (k.g + 1)) := by rw [one_mul]; exact h1
    _ ≤ _ := Nat.mul_le_mul_right _ h2

/-- `log x ≤ x`. -/
theorem log_le_self' {x : ℝ} (hx : 0 ≤ x) : log x ≤ x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, log_zero]
  · exact (log_le_sub_one_of_pos h).trans (by linarith)

/-- The constant `K` with `lhs D ≤ K D⁹`. -/
def Kbig : ℝ :=
  let a₁ := log ((k.K₇ * (k.g + 2) ^ (k.g + 1) : ℕ) : ℝ)
  let b₁ := a₁ + 6 * (k.g + 1) + 2 * k.g * k.h₁
  let b₂ := k.CS * (7 * (k.g + 1) + k.d₀ * (k.g + 1) * b₁ + 1)
  let b₃ := 2 * log k.c + 2 * (a₁ + 6 * (k.g + 1)) + 1
  let b₄ := 3 + k.d₀ + k.h₁ + k.N * k.c₀
  let b₅ := 3 + k.d₀ + b₁
  let b₆ := (k.g + 1) * (k.g + 1) + b₂ + (k.g + 1) * b₅
  2 * b₃ + 7 * (k.g + 1) + b₂ + k.g * log k.G + k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * b₄ ^ 2) +
    b₅ * b₆

theorem lhs_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : k.lhs D ≤ k.Kbig * (D : ℝ) ^ 9 := by
  set x : ℝ := D with hxdef
  have hx : 1 ≤ x := by exact_mod_cast hD
  have hx0 : 0 ≤ x := by linarith
  have hlogx : log x ≤ x := log_le_self' hx0
  have hlogx0 : 0 ≤ log x := log_nonneg hx
  have hg : (1 : ℝ) ≤ k.g := by exact_mod_cast hk.g
  have hd₀ : (1 : ℝ) ≤ k.d₀ := by exact_mod_cast hk.d₀
  have hN : (1 : ℝ) ≤ k.N := by exact_mod_cast hk.N
  have hc : 2 ≤ k.c := hk.c
  have hlogc : 0 ≤ log k.c := log_nonneg (by linarith)
  have hp (a b : ℕ) (h : a ≤ b) : x ^ a ≤ x ^ b := pow_le_pow_right₀ hx h
  -- the constant part of `log S`
  set a₁ := log ((k.K₇ * (k.g + 2) ^ (k.g + 1) : ℕ) : ℝ) with ha₁
  have ha₁0 : 0 ≤ a₁ := log_natCast_nonneg _
  have hSn : log (k.Sn D) ≤ a₁ + 6 * (k.g + 1) * x := by
    have e : ((k.Sn D : ℕ) : ℝ) = ((k.K₇ * (k.g + 2) ^ (k.g + 1) : ℕ) : ℝ) * x ^ (6 * (k.g + 1)) := by
      simp [Sn, hxdef]
    have hpos : (0 : ℝ) < ((k.K₇ * (k.g + 2) ^ (k.g + 1) : ℕ) : ℝ) := by
      have := one_le_Sn hk hD
      exact_mod_cast Nat.mul_pos (by have := hk.K₇; omega) (Nat.pos_pow_of_pos _ (by omega))
    rw [e, log_mul hpos.ne' (by positivity), log_pow]
    push_cast
    nlinarith
  set b₁ := a₁ + 6 * (k.g + 1) + 2 * k.g * k.h₁ with hb₁
  have hHy : k.Hy D ≤ b₁ * x := by
    unfold Hy
    have : 2 * k.g * k.h₁ ≤ 2 * k.g * k.h₁ * x := le_mul_of_one_le_right (by
      have := hk.h₁; positivity) hx
    nlinarith
  have hb₁0 : 0 ≤ b₁ := by have := hk.h₁; positivity
  have hHy0 : 0 ≤ k.Hy D := by
    unfold Hy
    have := log_natCast_nonneg (k.Sn D)
    have := hk.h₁
    positivity
  -- `log (L' + 1)^(g+1) ≤ 7 (g + 1) x`
  have hLp : (Lp D : ℝ) = x ^ 6 := by simp [Lp, hxdef]
  have hlogJ : log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) ≤ 7 * (k.g + 1) * x := by
    push_cast
    rw [log_pow, hLp]
    have h2 : x ^ 6 + 1 ≤ 2 * x ^ 6 := by nlinarith [one_le_pow₀ (n := 6) hx]
    have h3 : log (x ^ 6 + 1) ≤ log 2 + 6 * log x := by
      calc log (x ^ 6 + 1) ≤ log (2 * x ^ 6) := log_le_log (by positivity) h2
        _ = log 2 + 6 * log x := by
          rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
    have h4 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have : log (x ^ 6 + 1) ≤ 7 * x := by nlinarith
    nlinarith
  have hlogJ0 : 0 ≤ log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) := log_natCast_nonneg _
  -- `X ≤ b₂ x⁸`
  set b₂ := k.CS * (7 * (k.g + 1) + k.d₀ * (k.g + 1) * b₁ + 1) with hb₂
  have hdD : ((k.d₀ * D : ℕ) : ℝ) = k.d₀ * x := by simp [hxdef]
  have hX : k.X D ≤ b₂ * x ^ 8 := by
    unfold X
    rw [hdD, hLp]
    have hx8 : 1 ≤ x ^ 8 := one_le_pow₀ hx
    have e1 : 7 * (k.g + 1) * x ≤ 7 * (k.g + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_left (by simpa using hp 1 8 (by norm_num)) (by positivity)
    have e2 : k.d₀ * x * ((k.g + 1) * x ^ 6 * k.Hy D) ≤ k.d₀ * (k.g + 1) * b₁ * x ^ 8 := by
      have : k.d₀ * x * ((k.g + 1) * x ^ 6 * k.Hy D) =
          k.d₀ * (k.g + 1) * x ^ 7 * k.Hy D := by ring
      rw [this]
      calc k.d₀ * (k.g + 1) * x ^ 7 * k.Hy D ≤ k.d₀ * (k.g + 1) * x ^ 7 * (b₁ * x) := by
            gcongr
        _ = k.d₀ * (k.g + 1) * b₁ * x ^ 8 := by ring
    have hCS := hk.CS
    calc k.CS * (log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) + k.d₀ * x * ((k.g + 1) * x ^ 6 *
          k.Hy D) + 1)
        ≤ k.CS * (7 * (k.g + 1) * x ^ 8 + k.d₀ * (k.g + 1) * b₁ * x ^ 8 + x ^ 8) := by
          gcongr
          exact hlogJ.trans e1
      _ = b₂ * x ^ 8 := by rw [hb₂]; ring
  have hb₂0 : 0 ≤ b₂ := by have := hk.CS; positivity
  have hX0 : 0 ≤ k.X D := by
    unfold X
    have := hk.CS
    have : 0 ≤ ((k.d₀ * D : ℕ) : ℝ) * ((k.g + 1) * Lp D * k.Hy D) := by positivity
    positivity
  -- `log R ≤ b₃ x`
  set b₃ := 2 * log k.c + 2 * (a₁ + 6 * (k.g + 1)) + 1 with hb₃
  have hR : log (k.R D) ≤ b₃ * x := by
    unfold R
    have hS1 : (1 : ℝ) ≤ k.Sn D := by exact_mod_cast one_le_Sn hk hD
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    have : 2 * log k.c ≤ 2 * log k.c * x := le_mul_of_one_le_right (by positivity) hx
    push_cast
    nlinarith
  have hb₃0 : 0 ≤ b₃ := by positivity
  -- `rW ≤ b₄ x` and `cL ≤ b₅ x`
  set b₄ := 3 + k.d₀ + k.h₁ + k.N * k.c₀ with hb₄
  have hc₀ := hk.c₀
  have hh₁ := hk.h₁
  have hrW : k.rW D ≤ b₄ * x := by
    unfold rW
    rw [hdD]
    have : 3 + k.h₁ + k.N * k.c₀ ≤ (3 + k.h₁ + k.N * k.c₀) * x :=
      le_mul_of_one_le_right (by positivity) hx
    nlinarith
  have hrW0 : 0 ≤ k.rW D := by unfold rW; positivity
  set b₅ := 3 + k.d₀ + b₁ with hb₅
  have hcL : k.cL D ≤ b₅ * x := by
    unfold cL
    rw [hdD]
    have : (3 : ℝ) ≤ 3 * x := by linarith
    nlinarith
  have hcL0 : 0 ≤ k.cL D := by unfold cL; positivity
  set b₆ := (k.g + 1) * (k.g + 1) + b₂ + (k.g + 1) * b₅ with hb₆
  have hb₅0 : 0 ≤ b₅ := by positivity
  have hG := one_le_G hk
  have hlogG : 0 ≤ log k.G := log_nonneg hG
  have hcb : 0 ≤ k.cθ * (1 + k.cb ^ 2) := mul_nonneg hk.cθ (by positivity)
  -- the six terms
  have t1 : ((Lp D : ℝ) + 1) * log (k.R D) ≤ 2 * b₃ * x ^ 9 := by
    rw [hLp]
    have hR0 : 0 ≤ log (k.R D) := by
      unfold R
      have hS1 : (1 : ℝ) ≤ k.Sn D := by exact_mod_cast one_le_Sn hk hD
      have : (1 : ℝ) ≤ k.c ^ 2 * (k.Sn D : ℝ) ^ 2 * D := by
        have h1 : (1 : ℝ) ≤ k.c ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (k.Sn D : ℝ) ^ 2 := one_le_pow₀ hS1
        have := mul_le_mul h1 h2 zero_le_one (by positivity)
        have := mul_le_mul this hx zero_le_one (by positivity)
        simpa [hxdef] using this
      exact log_nonneg this
    calc (x ^ 6 + 1) * log (k.R D) ≤ (2 * x ^ 6) * (b₃ * x) := by
          gcongr
          nlinarith [one_le_pow₀ (n := 6) hx]
      _ = 2 * b₃ * x ^ 7 := by ring
      _ ≤ 2 * b₃ * x ^ 9 := by gcongr; exact hp 7 9 (by norm_num)
  have t2 : log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) ≤ 7 * (k.g + 1) * x ^ 9 :=
    hlogJ.trans (mul_le_mul_of_nonneg_left (by simpa using hp 1 9 (by norm_num)) (by positivity))
  have t3 : k.X D ≤ b₂ * x ^ 9 := hX.trans (by gcongr; exact hp 8 9 (by norm_num))
  have t4 : k.g * (Lp D : ℝ) * log k.G ≤ k.g * log k.G * x ^ 9 := by
    rw [hLp]
    calc (k.g : ℝ) * x ^ 6 * log k.G = k.g * log k.G * x ^ 6 := by ring
      _ ≤ k.g * log k.G * x ^ 9 := by gcongr; exact hp 6 9 (by norm_num)
  have t5 : k.g * (Lp D : ℝ) * (k.cθ * (1 + k.cb ^ 2) + 2 * k.rW D ^ 2) ≤
      k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * b₄ ^ 2) * x ^ 9 := by
    rw [hLp]
    have hr2 : k.rW D ^ 2 ≤ b₄ ^ 2 * x ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hrW0 hrW 2
    calc (k.g : ℝ) * x ^ 6 * (k.cθ * (1 + k.cb ^ 2) + 2 * k.rW D ^ 2)
        ≤ k.g * x ^ 6 * (k.cθ * (1 + k.cb ^ 2) * x ^ 2 + 2 * (b₄ ^ 2 * x ^ 2)) := by
          gcongr
          exact le_mul_of_one_le_right hcb (one_le_pow₀ hx)
      _ = k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * b₄ ^ 2) * x ^ 8 := by ring
      _ ≤ _ := by gcongr; exact hp 8 9 (by norm_num)
  have t6 : k.cL D * ((k.g + 1) * (k.g + 1) * Lp D + k.X D + (k.g + 1) * Lp D * k.cL D) ≤
      b₅ * b₆ * x ^ 9 := by
    rw [hLp]
    have hin : (k.g + 1) * (k.g + 1) * x ^ 6 + k.X D + (k.g + 1) * x ^ 6 * k.cL D ≤
        b₆ * x ^ 8 := by
      have e1 : (k.g + 1) * (k.g + 1) * x ^ 6 ≤ (k.g + 1) * (k.g + 1) * x ^ 8 := by
        gcongr; exact hp 6 8 (by norm_num)
      have e2 : (k.g + 1) * x ^ 6 * k.cL D ≤ (k.g + 1) * b₅ * x ^ 8 := by
        calc (k.g + 1) * x ^ 6 * k.cL D ≤ (k.g + 1) * x ^ 6 * (b₅ * x) := by gcongr
          _ = (k.g + 1) * b₅ * x ^ 7 := by ring
          _ ≤ _ := by gcongr; exact hp 7 8 (by norm_num)
      rw [hb₆]
      nlinarith
    have hin0 : 0 ≤ (k.g + 1) * (k.g + 1) * x ^ 6 + k.X D + (k.g + 1) * x ^ 6 * k.cL D := by
      positivity
    calc k.cL D * ((k.g + 1) * (k.g + 1) * x ^ 6 + k.X D + (k.g + 1) * x ^ 6 * k.cL D)
        ≤ (b₅ * x) * (b₆ * x ^ 8) := mul_le_mul hcL hin hin0 (by positivity)
      _ = b₅ * b₆ * x ^ 9 := by ring
  have : k.lhs D ≤ (2 * b₃ + 7 * (k.g + 1) + b₂ + k.g * log k.G +
      k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * b₄ ^ 2) + b₅ * b₆) * x ^ 9 := by
    unfold lhs
    nlinarith
  exact this.trans_eq (by simp only [Kbig]; rfl)

/-- The final inequality holds for large `D`. -/
theorem exists_D₀ (hk : k.Ok) : ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
    k.lhs D < S₀ D ∧ 4 * k.d₀ ≤ D ∧ 3 ≤ D := by
  refine ⟨⌈k.Kbig⌉₊ + 4 * k.d₀ + 3, by omega, fun D hD => ⟨?_, by omega, by omega⟩⟩
  have hD1 : 1 ≤ D := by omega
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hK : k.Kbig < D := by
    have h1 : k.Kbig ≤ ⌈k.Kbig⌉₊ := Nat.le_ceil _
    have h2 : (⌈k.Kbig⌉₊ : ℝ) + 1 ≤ D := by exact_mod_cast (by omega : ⌈k.Kbig⌉₊ + 1 ≤ D)
    linarith
  calc k.lhs D ≤ k.Kbig * (D : ℝ) ^ 9 := lhs_le hk hD1
    _ < (D : ℝ) * (D : ℝ) ^ 9 := mul_lt_mul_of_pos_right hK (by positivity)
    _ = (S₀ D : ℝ) := by simp [S₀]; ring

end Consts

end

end Masser.S8a.Num
