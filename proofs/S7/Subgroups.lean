import masser.Scaffold.S6.Bezout
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# S7a. The product `𝔾_a × E` and its algebraic subgroups

* `ProjGroup.gaProd`: for an embedded group variety `E ⊆ ℙ^σ`, the group `ℂ × E.G`
  embedded in `ℙ^(Fin 2 × σ)` by the Segre map `(z, x) ↦ [1 : z] ⊗ x`.
* `eq_prod_of_infinite_fst` (structure lemma): for `E` simple, a proper algebraic
  subgroup `H` of `𝔾_a × E` whose projection to `ℂ` is infinite is `ℂ × B` with `B` finite.
  Proof: `H°` is a connected algebraic subgroup; there are no nonzero algebraic
  homomorphisms between `𝔾_a` and an abelian variety, so `H° = H₁ × H₂`, hence
  `H° = ℂ × 0` (`H` proper, `E` simple), and `H = ℂ × π_E(H)` with `π_E(H) ≅ H/H°` finite
  (Kolchin, *Algebraic groups and algebraic dependence*, Amer. J. Math. 90 (1968);
  Masser 1984, proof of Lemma 4).
* `dim_gaProd_prod` and `card_le_deg_gaProd_prod`: `ℂ × B` has dimension `1` and degree
  at least `#B` (its components are the lines `ℂ × {b}`; from S6b `card_le_deg`).

These replace Masser's Lemmas 2 and 4 in the proof of S7c: with Philippon's zero
estimate (S7b) for `Σ = {s (1, P) : s ≤ S₁}` no stabilizer construction is needed.
-/

namespace Masser

/-! ### Helpers (duplicates of the S0 API in `wt/wip/proofs/S0/Embedded.lean`) -/

section Helpers

open MvPolynomial

variable {ι M R : Type*} [AddCommMonoid M] [CommSemiring R]

theorem eval_mul_of_isWeightedHomogeneous' {w : ι → M} {φ : MvPolynomial ι R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) (χ : Multiplicative M →* R) (x : ι → R) :
    eval (fun i => χ (.ofAdd (w i)) * x i) φ = χ (.ofAdd m) * eval x φ := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hφ (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

theorem eval_smul_of_isHomogeneous' {φ : MvPolynomial ι R} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (c : R) (x : ι → R) : eval (c • x) φ = c ^ n * eval x φ := by
  have h := eval_mul_of_isWeightedHomogeneous' hφ (powersHom R c) x
  simp only [Pi.one_apply, powersHom_apply, toAdd_ofAdd, pow_one] at h
  rw [← h]
  rfl

/-- The character `(p, q) ↦ a ^ p * b ^ q` of `ℕ × ℕ`. -/
def bipow' (a b : R) : Multiplicative (ℕ × ℕ) →* R where
  toFun x := a ^ x.toAdd.1 * b ^ x.toAdd.2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]
    ring

theorem eval_sumElim_smul' {τ υ : Type*} {φ : MvPolynomial (τ ⊕ υ) R} {a b : ℕ}
    (hφ : φ.IsWeightedHomogeneous
      (Sum.elim (fun _ => ((1 : ℕ), (0 : ℕ))) fun _ => ((0 : ℕ), (1 : ℕ))) (a, b))
    (c d : R) (u : τ → R) (v : υ → R) :
    eval (Sum.elim (c • u) (d • v)) φ = (c ^ a * d ^ b) * eval (Sum.elim u v) φ := by
  have h := eval_mul_of_isWeightedHomogeneous' hφ (bipow' c d) (Sum.elim u v)
  convert h using 3
  · funext i
    rcases i with i | i <;> simp [bipow']
  · simp [bipow']

theorem isWeightedHomogeneous_rename {κ : Type*} {w : ι → M} {φ : MvPolynomial ι R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) (f : ι → κ) (w' : κ → M) (hw : ∀ i, w' (f i) = w i) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  rw [← φ.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hφ (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp [hw]

end Helpers

namespace PS

variable {σ : Type}

theorem rep_ne_zero' (x : PS σ) : x.rep ≠ 0 :=
  Projectivization.rep_nonzero (K := ℂ) (V := σ → ℂ) x

theorem mk_rep' (x : PS σ) : mk x.rep x.rep_ne_zero' = x :=
  Projectivization.mk_rep (K := ℂ) (V := σ → ℂ) x

theorem mk_eq_mk_iff' {v w : σ → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk v hv = mk w hw ↔ ∃ a : ℂˣ, a • w = v :=
  Projectivization.mk_eq_mk_iff ℂ v w hv hw

theorem exists_rep_eq_smul' {x : PS σ} {v : σ → ℂ} {hv : v ≠ 0} (h : mk v hv = x) :
    ∃ a : ℂˣ, x.rep = a • v := by
  subst h
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact ⟨a, ha.symm⟩

end PS

namespace ProjGroup

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

/-- Segre coordinates of `(z, x)`: `(k, i) ↦ (1, z)ₖ · xᵢ`. -/
noncomputable def gaProdRep (z : ℂ) (x : E.G) : Fin 2 × σ → ℂ :=
  fun k => (if k.1 = 0 then 1 else z) * (E.ι x).rep k.2

theorem gaProdRep_ne_zero (z : ℂ) (x : E.G) : E.gaProdRep z x ≠ 0 := by
  intro h
  apply Projectivization.rep_nonzero (show Projectivization ℂ (σ → ℂ) from E.ι x)
  funext i
  have := congrFun h (0, i)
  simp only [gaProdRep, ite_true, one_mul, Pi.zero_apply] at this
  exact this

/-- The Segre embedding of `ℂ × E.G`. -/
noncomputable def gaProdι (p : ℂ × E.G) : PS (Fin 2 × σ) :=
  PS.mk _ (E.gaProdRep_ne_zero p.1 p.2)

/-! ### Segre vectors -/

/-- The Segre vector `(1, z) ⊗ u`. -/
def segre (z : ℂ) (u : σ → ℂ) : Fin 2 × σ → ℂ := fun k => (if k.1 = 0 then 1 else z) * u k.2

omit [Fintype σ] in
theorem segre_smul (z c : ℂ) (u : σ → ℂ) : segre z (c • u) = c • segre z u := by
  funext k
  simp only [segre, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype σ] in
theorem segre_ne_zero (z : ℂ) {u : σ → ℂ} (hu : u ≠ 0) : segre z u ≠ 0 := by
  intro h
  apply hu
  funext i
  simpa [segre] using congrFun h (0, i)

theorem gaProdRep_eq (z : ℂ) (x : E.G) : E.gaProdRep z x = segre z (E.ι x).rep := rfl

theorem gaProdι_eq_mk (p : ℂ × E.G) :
    E.gaProdι p = PS.mk (segre p.1 (E.ι p.2).rep) (segre_ne_zero _ (PS.rep_ne_zero' _)) := rfl

theorem exists_rep_gaProdι (z : ℂ) (x : E.G) :
    ∃ c : ℂˣ, (E.gaProdι (z, x)).rep = (c : ℂ) • segre z (E.ι x).rep := by
  obtain ⟨c, hc⟩ := PS.exists_rep_eq_smul' (E.gaProdι_eq_mk (z, x)).symm
  exact ⟨c, by rw [hc, Units.smul_def]⟩

theorem gaProdι_injective : Function.Injective E.gaProdι := by
  rintro ⟨z, x⟩ ⟨z', x'⟩ h
  rw [gaProdι_eq_mk, gaProdι_eq_mk, PS.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 : ∀ i, (a : ℂ) * (E.ι x').rep i = (E.ι x).rep i := fun i => by
    simpa [segre, Units.smul_def] using congrFun ha (0, i)
  have h1 : ∀ i, (a : ℂ) * (z' * (E.ι x').rep i) = z * (E.ι x).rep i := fun i => by
    simpa [segre, Units.smul_def] using congrFun ha (1, i)
  have hx : E.ι x = E.ι x' := by
    rw [← PS.mk_rep' (E.ι x), ← PS.mk_rep' (E.ι x'), PS.mk_eq_mk_iff']
    exact ⟨a, funext fun i => by simpa [Units.smul_def] using h0 i⟩
  have hxx := E.injective hx
  subst hxx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (PS.rep_ne_zero' (E.ι x))
  have ha1 : (a : ℂ) = 1 := by
    have := h0 i
    exact (mul_eq_right₀ hi).mp this
  have hz : z' = z := by
    have := h1 i
    rw [ha1, one_mul] at this
    exact mul_right_cancel₀ hi this
  rw [hz]

/-! ### The group laws -/

open MvPolynomial in
/-- The bihomogeneous addition laws of `𝔾_a × E` built from those of `E`:
`(A_k ⊗ F_j)` with `A₀ = s₀ t₀`, `A₁ = s₁ t₀ + s₀ t₁`, read in Segre coordinates through
the columns `l, l'`. -/
noncomputable def addG {J : Type} (F : J → σ → MvPolynomial (σ ⊕ σ) ℂ) (jl : J × σ × σ)
    (k : Fin 2 × σ) : MvPolynomial ((Fin 2 × σ) ⊕ (Fin 2 × σ)) ℂ :=
  (if k.1 = 0 then X (.inl (0, jl.2.1)) * X (.inr (0, jl.2.2))
    else X (.inl (1, jl.2.1)) * X (.inr (0, jl.2.2)) +
      X (.inl (0, jl.2.1)) * X (.inr (1, jl.2.2))) *
    rename (Sum.map (fun i => ((0 : Fin 2), i)) fun i => ((0 : Fin 2), i)) (F jl.1 k.2)

/-- The bidegree weights. -/
abbrev biW (τ : Type) : τ ⊕ τ → ℕ × ℕ := Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)

omit [Fintype σ] in
open MvPolynomial in
theorem addG_isWeightedHomogeneous {J : Type} {F : J → σ → MvPolynomial (σ ⊕ σ) ℂ} {a b : ℕ}
    (hF : ∀ j i, (F j i).IsWeightedHomogeneous (biW σ) (a, b)) (jl : J × σ × σ)
    (k : Fin 2 × σ) : (addG F jl k).IsWeightedHomogeneous (biW (Fin 2 × σ)) (a + 1, b + 1) := by
  have hl : ∀ m, (X (.inl m) : MvPolynomial ((Fin 2 × σ) ⊕ (Fin 2 × σ)) ℂ).IsWeightedHomogeneous
      (biW (Fin 2 × σ)) (1, 0) := fun m => isWeightedHomogeneous_X ℂ _ _
  have hr : ∀ m, (X (.inr m) : MvPolynomial ((Fin 2 × σ) ⊕ (Fin 2 × σ)) ℂ).IsWeightedHomogeneous
      (biW (Fin 2 × σ)) (0, 1) := fun m => isWeightedHomogeneous_X ℂ _ _
  have hA : (if k.1 = 0 then X (.inl (0, jl.2.1)) * X (.inr (0, jl.2.2))
      else X (.inl (1, jl.2.1)) * X (.inr (0, jl.2.2)) +
        X (.inl (0, jl.2.1)) * X (.inr (1, jl.2.2)) :
          MvPolynomial ((Fin 2 × σ) ⊕ (Fin 2 × σ)) ℂ).IsWeightedHomogeneous
      (biW (Fin 2 × σ)) ((1, 0) + (0, 1)) := by
    split_ifs
    · exact (hl _).mul (hr _)
    · exact ((hl _).mul (hr _)).add ((hl _).mul (hr _))
  have hR := isWeightedHomogeneous_rename (hF jl.1 k.2)
    (Sum.map (fun i => ((0 : Fin 2), i)) fun i => ((0 : Fin 2), i)) (biW (Fin 2 × σ))
    (by rintro (i | i) <;> rfl)
  have e : ((1, 0) + (0, 1) + (a, b) : ℕ × ℕ) = (a + 1, b + 1) := by
    ext <;> simp [add_comm]
  exact e ▸ hA.mul hR

omit [Fintype σ] in
open MvPolynomial in
theorem eval_addG {J : Type} {F : J → σ → MvPolynomial (σ ⊕ σ) ℂ} {a b : ℕ}
    (hF : ∀ j i, (F j i).IsWeightedHomogeneous (biW σ) (a, b)) (jl : J × σ × σ)
    (c c' z z' : ℂ) (u u' : σ → ℂ) :
    (fun k => eval (Sum.elim (c • segre z u) (c' • segre z' u')) (addG F jl k)) =
      (c ^ (a + 1) * c' ^ (b + 1) * u jl.2.1 * u' jl.2.2) •
        segre (z + z') (fun i => eval (Sum.elim u u') (F jl.1 i)) := by
  funext k
  have hcomp : (Sum.elim (c • segre z u) (c' • segre z' u') ∘
      Sum.map (fun i => ((0 : Fin 2), i)) fun i => ((0 : Fin 2), i)) = Sum.elim (c • u) (c' • u') := by
    funext i
    rcases i with i | i <;> simp [segre]
  simp only [addG, map_mul, eval_rename, hcomp, eval_sumElim_smul' (hF jl.1 k.2)]
  rcases k with ⟨k, i⟩
  fin_cases k
  · simp [segre]
    ring
  · simp [segre]
    ring

theorem gaProdι_addLaw :
    IsLocalLaw (fun _ => True) E.gaProdι E.gaProdι fun x y => E.gaProdι (x + y) := by
  obtain ⟨J, _, a, b, F, -, hhom, hex, hlaw⟩ := E.addLaw
  refine ⟨J × σ × σ, inferInstance, a + 1, b + 1, addG F, fun _ _ _ => trivial,
    addG_isWeightedHomogeneous hhom, ?_, ?_⟩
  · rintro ⟨z, x⟩ ⟨z', y⟩
    obtain ⟨c, hc⟩ := E.exists_rep_gaProdι z x
    obtain ⟨c', hc'⟩ := E.exists_rep_gaProdι z' y
    obtain ⟨j, hj⟩ := hex x y
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (PS.rep_ne_zero' (E.ι x))
    obtain ⟨l', hl'⟩ := Function.ne_iff.mp (PS.rep_ne_zero' (E.ι y))
    refine ⟨(j, l, l'), ?_⟩
    rw [hc, hc', eval_addG hhom]
    refine smul_ne_zero ?_ (segre_ne_zero _ hj)
    simp only [Pi.zero_apply] at hl hl'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ c.ne_zero)
      (pow_ne_zero _ c'.ne_zero)) hl) hl'
  · rintro ⟨z, x⟩ ⟨z', y⟩ jl h
    obtain ⟨c, hc⟩ := E.exists_rep_gaProdι z x
    obtain ⟨c', hc'⟩ := E.exists_rep_gaProdι z' y
    have hT := eval_addG hhom jl c c' z z' (E.ι x).rep (E.ι y).rep
    rw [← hc, ← hc'] at hT
    set lam := (c : ℂ) ^ (a + 1) * c' ^ (b + 1) * (E.ι x).rep jl.2.1 * (E.ι y).rep jl.2.2
    set Fj := fun i => MvPolynomial.eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F jl.1 i)
    have hlam : lam ≠ 0 := by
      intro h0
      apply h
      rw [hT, h0, zero_smul]
    have hFj : Fj ≠ 0 := by
      intro h0
      apply h
      rw [hT, h0]
      funext k
      simp [segre]
    obtain ⟨μ, hμ⟩ := PS.exists_rep_eq_smul' (hlaw x y jl.1 hFj)
    simp only at hμ
    show _ = E.gaProdι (z + z', x + y)
    rw [E.gaProdι_eq_mk (z + z', x + y), PS.mk_eq_mk_iff']
    refine ⟨Units.mk0 lam hlam * μ⁻¹, ?_⟩
    rw [hT]
    simp only
    rw [hμ, Units.smul_def μ, segre_smul, Units.smul_def, smul_smul]
    congr 1
    rw [Units.val_mul, Units.val_mk0, mul_assoc, Units.inv_mul, mul_one]

open MvPolynomial in
/-- The negation laws of `𝔾_a × E`: `(±s_k) ⊗ N_j`, read through the column `l`. -/
noncomputable def negG {J : Type} (N : J → σ → MvPolynomial σ ℂ) (jl : J × σ)
    (k : Fin 2 × σ) : MvPolynomial (Fin 2 × σ) ℂ :=
  (if k.1 = 0 then X (0, jl.2) else -X (1, jl.2)) *
    rename (fun i => ((0 : Fin 2), i)) (N jl.1 k.2)

omit [Fintype σ] in
open MvPolynomial in
theorem eval_negG {J : Type} {N : J → σ → MvPolynomial σ ℂ} {d : ℕ}
    (hN : ∀ j i, (N j i).IsHomogeneous d) (jl : J × σ) (c z : ℂ) (u : σ → ℂ) :
    (fun k => eval (c • segre z u) (negG N jl k)) =
      (c ^ (d + 1) * u jl.2) • segre (-z) (fun i => eval u (N jl.1 i)) := by
  funext k
  have hcomp : ((c • segre z u) ∘ fun i => ((0 : Fin 2), i)) = c • u := by
    funext i
    simp [segre]
  simp only [negG, map_mul, eval_rename, hcomp, eval_smul_of_isHomogeneous' (hN jl.1 k.2)]
  rcases k with ⟨k, i⟩
  fin_cases k
  · simp [segre]
    ring
  · simp [segre]
    ring

theorem gaProdι_negLaw : ∃ d, IsLocalMap (fun _ => True) d E.gaProdι E.gaProdι fun x => -x := by
  obtain ⟨d, J, _, N, -, hhom, hex, hlaw⟩ := E.negLaw
  refine ⟨d + 1, J × σ, inferInstance, negG N, fun _ _ _ => trivial, fun jl k => ?_, ?_, ?_⟩
  · simp only [negG]
    have hX : ∀ m, (MvPolynomial.X m : MvPolynomial (Fin 2 × σ) ℂ).IsHomogeneous 1 :=
      fun m => MvPolynomial.isHomogeneous_X _ _
    rw [add_comm]
    refine MvPolynomial.IsHomogeneous.mul ?_ (MvPolynomial.IsHomogeneous.rename_isHomogeneous
      (hhom jl.1 k.2))
    split_ifs
    · exact hX _
    · exact (hX _).neg
  · rintro ⟨z, x⟩
    obtain ⟨c, hc⟩ := E.exists_rep_gaProdι z x
    obtain ⟨j, hj⟩ := hex x
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (PS.rep_ne_zero' (E.ι x))
    refine ⟨(j, l), ?_⟩
    rw [hc, eval_negG hhom]
    simp only [Pi.zero_apply] at hl
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ c.ne_zero) hl) (segre_ne_zero _ hj)
  · rintro ⟨z, x⟩ jl h
    obtain ⟨c, hc⟩ := E.exists_rep_gaProdι z x
    have hT := eval_negG hhom jl c z (E.ι x).rep
    rw [← hc] at hT
    set lam := (c : ℂ) ^ (d + 1) * (E.ι x).rep jl.2
    set Nj := fun i => MvPolynomial.eval (E.ι x).rep (N jl.1 i)
    have hlam : lam ≠ 0 := by
      intro h0
      apply h
      rw [hT, h0, zero_smul]
    have hNj : Nj ≠ 0 := by
      intro h0
      apply h
      rw [hT, h0]
      funext k
      simp [segre]
    obtain ⟨μ, hμ⟩ := PS.exists_rep_eq_smul' (hlaw x jl.1 hNj)
    simp only at hμ
    show _ = E.gaProdι (-z, -x)
    rw [E.gaProdι_eq_mk (-z, -x), PS.mk_eq_mk_iff']
    refine ⟨Units.mk0 lam hlam * μ⁻¹, ?_⟩
    rw [hT]
    simp only
    rw [hμ, Units.smul_def μ, segre_smul, Units.smul_def, smul_smul]
    congr 1
    rw [Units.val_mul, Units.val_mk0, mul_assoc, Units.inv_mul, mul_one]

/-! ### Topology of the Segre embedding -/

omit [Fintype σ] in
theorem isOpen_setOf_eval_ne_zero' {τ : Type} {p : MvPolynomial τ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : IsOpen {x : PS τ | MvPolynomial.eval x.rep p ≠ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, n, hp, rfl⟩

omit [Fintype σ] in
theorem isClosed_setOf_eval_eq_zero' {τ : Type} {p : MvPolynomial τ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : IsClosed {x : PS τ | MvPolynomial.eval x.rep p = 0} := by
  rw [← isOpen_compl_iff]
  exact isOpen_setOf_eval_ne_zero' hp

omit [Fintype σ] in
/-- Homogeneous polynomials at the representative of `mk v`. -/
theorem eval_rep_mk_ne_zero_iff {τ : Type} {p : MvPolynomial τ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) {v : τ → ℂ} (hv : v ≠ 0) :
    MvPolynomial.eval (PS.mk v hv).rep p ≠ 0 ↔ MvPolynomial.eval v p ≠ 0 := by
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul' (x := PS.mk v hv) rfl
  rw [ha, Units.smul_def, eval_smul_of_isHomogeneous' hp]
  exact ⟨fun h h' => h (by rw [h', mul_zero]),
    fun h => mul_ne_zero (pow_ne_zero _ a.ne_zero) h⟩

omit [Fintype σ] in
theorem eval_eval₂_C {τ υ : Type} (g : υ → MvPolynomial τ ℂ) (v : τ → ℂ)
    (p : MvPolynomial υ ℂ) :
    MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C g p) =
      MvPolynomial.eval (fun k => MvPolynomial.eval v (g k)) p := by
  rw [show MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C g p) =
      MvPolynomial.eval₂ ((MvPolynomial.eval v).comp MvPolynomial.C)
        (fun k => MvPolynomial.eval v (g k)) p from
      MvPolynomial.eval₂_comp_left (MvPolynomial.eval v) _ _ _]
  congr 1
  ext r
  simp

/-- The map `[x] ↦ [(1, z) ⊗ x]`. -/
noncomputable def segreAt (z : ℂ) (x : PS σ) : PS (Fin 2 × σ) :=
  PS.mk (segre z x.rep) (segre_ne_zero z (PS.rep_ne_zero' x))

omit [Fintype σ] in
theorem continuous_segreAt (z : ℂ) : Continuous (segreAt (σ := σ) z) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨p, n, hp, rfl⟩
  let g : Fin 2 × σ → MvPolynomial σ ℂ := fun k =>
    MvPolynomial.C (if k.1 = 0 then 1 else z) * MvPolynomial.X k.2
  have hg : ∀ k, (g k).IsHomogeneous 1 := fun k =>
    (MvPolynomial.isHomogeneous_X ℂ k.2).C_mul _
  have hq := hp.eval₂ MvPolynomial.C g (fun r => MvPolynomial.isHomogeneous_C σ r) hg
  convert isOpen_setOf_eval_ne_zero' hq using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, segreAt]
  rw [eval_rep_mk_ne_zero_iff hp, eval_eval₂_C]
  have : (fun k => MvPolynomial.eval x.rep (g k)) = segre z x.rep := by
    funext k
    simp only [g, segre, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [this]

theorem gaProdι_eq_segreAt (z : ℂ) (x : E.G) : E.gaProdι (z, x) = segreAt z (E.ι x) := rfl

omit [Fintype σ] in
/-- Along a line `z ↦ [(1, z) ⊗ u]`, an open set is met in an empty or cofinite set. -/
theorem line_preimage_open (u : σ → ℂ) (hu : u ≠ 0) {U : Set (PS (Fin 2 × σ))}
    (hU : IsOpen U) :
    {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ U} = ∅ ∨
      {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ U}ᶜ.Finite := by
  induction hU with
  | basic U hU =>
    obtain ⟨p, n, hp, rfl⟩ := hU
    let g : Fin 2 × σ → Polynomial ℂ := fun k =>
      if k.1 = 0 then Polynomial.C (u k.2) else Polynomial.C (u k.2) * Polynomial.X
    set f : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C g p
    have hf : ∀ z, f.eval z = MvPolynomial.eval (segre z u) p := by
      intro z
      rw [show f.eval z = Polynomial.evalRingHom z f from rfl,
        MvPolynomial.eval₂_comp_left]
      congr 1
      · ext r
        simp
      · funext k
        rcases k with ⟨k, i⟩
        fin_cases k
        · simp [g, segre]
        · simp [g, segre]
          ring
    have hset : {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈
        {x : PS (Fin 2 × σ) | MvPolynomial.eval x.rep p ≠ 0}} = {z | f.eval z ≠ 0} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [eval_rep_mk_ne_zero_iff hp, hf]
    rw [hset]
    by_cases h0 : f = 0
    · left
      ext z
      simp [h0]
    · right
      convert Polynomial.finite_setOfPred_isRoot h0 using 1
      ext z
      simp
  | univ =>
    right
    simp
  | inter U V _ _ hU hV =>
    rw [show {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ U ∩ V} =
      {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ U} ∩
        {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ V} from rfl]
    rcases hU with hU | hU
    · left
      simp [hU]
    rcases hV with hV | hV
    · left
      simp [hV]
    right
    rw [Set.compl_inter]
    exact hU.union hV
  | sUnion 𝒰 _ h =>
    by_cases hall : ∀ U ∈ 𝒰, {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ U} = ∅
    · left
      ext z
      simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro U hU hz
      have := hall U hU
      rw [Set.eq_empty_iff_forall_notMem] at this
      exact this z hz
    · push Not at hall
      obtain ⟨U, hU, hne⟩ := hall
      right
      refine ((h U hU).resolve_left (Set.nonempty_iff_ne_empty.mp hne)).subset ?_
      intro z hz hzU
      exact hz ⟨U, hU, hzU⟩

theorem gaProdι_isIrreducible : IsIrreducible (Set.range E.gaProdι) := by
  refine ⟨⟨_, 0, rfl⟩, fun U V hU hV ⟨_, ⟨p, rfl⟩, hpU⟩ ⟨_, ⟨q, rfl⟩, hqV⟩ => ?_⟩
  -- the sets of `x` whose line meets `U`, resp. `V`
  set WU : Set (PS σ) := ⋃ z : ℂ, segreAt z ⁻¹' U
  set WV : Set (PS σ) := ⋃ z : ℂ, segreAt z ⁻¹' V
  have hWU : IsOpen WU := isOpen_iUnion fun z => hU.preimage (continuous_segreAt z)
  have hWV : IsOpen WV := isOpen_iUnion fun z => hV.preimage (continuous_segreAt z)
  obtain ⟨_, ⟨x, rfl⟩, hxU, hxV⟩ := E.isIrreducible.2 WU WV hWU hWV
    ⟨E.ι p.2, ⟨p.2, rfl⟩, Set.mem_iUnion.mpr ⟨p.1, hpU⟩⟩
    ⟨E.ι q.2, ⟨q.2, rfl⟩, Set.mem_iUnion.mpr ⟨q.1, hqV⟩⟩
  obtain ⟨z₁, hz₁⟩ := Set.mem_iUnion.mp hxU
  obtain ⟨z₂, hz₂⟩ := Set.mem_iUnion.mp hxV
  have hu := PS.rep_ne_zero' (E.ι x)
  have cU := (line_preimage_open _ hu hU).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨z₁, hz₁⟩)
  have cV := (line_preimage_open _ hu hV).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨z₂, hz₂⟩)
  obtain ⟨z, hz⟩ := (cU.union cV).infinite_compl.nonempty
  simp only [Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz
  exact ⟨E.gaProdι (z, x), ⟨(z, x), rfl⟩, hz.1, hz.2⟩

/-- The open set where the `0`-th Segre row does not vanish. -/
def rowZeroNe : Set (PS (Fin 2 × σ)) := {P | (fun i => P.rep (0, i)) ≠ 0}

/-- The projection `[w] ↦ [w₀]` on `rowZeroNe`. -/
noncomputable def proj0 (P : rowZeroNe (σ := σ)) : PS σ := PS.mk _ P.2

omit [Fintype σ] in
theorem isOpen_rowZeroNe : IsOpen (rowZeroNe (σ := σ)) := by
  have : rowZeroNe (σ := σ) =
      ⋃ i : σ, {P : PS (Fin 2 × σ) | MvPolynomial.eval P.rep (MvPolynomial.X (0, i)) ≠ 0} := by
    ext P
    simp [rowZeroNe, Function.ne_iff]
  rw [this]
  exact isOpen_iUnion fun i => isOpen_setOf_eval_ne_zero' (MvPolynomial.isHomogeneous_X ℂ _)

omit [Fintype σ] in
theorem continuous_proj0 : Continuous (proj0 (σ := σ)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨p, n, hp, rfl⟩
  have hq : (MvPolynomial.rename (fun i : σ => ((0 : Fin 2), i)) p).IsHomogeneous n :=
    hp.rename_isHomogeneous
  convert (isOpen_setOf_eval_ne_zero' hq).preimage continuous_subtype_val using 1
  ext P
  exact (eval_rep_mk_ne_zero_iff hp (v := fun i => (P : PS (Fin 2 × σ)).rep (0, i)) P.2).trans
    (by
      show _ ↔ MvPolynomial.eval _ (MvPolynomial.rename _ p) ≠ 0
      rw [MvPolynomial.eval_rename]
      rfl)

/-- The Segre rank-one condition `w₀ᵢ w₁ⱼ = w₀ⱼ w₁ᵢ`. -/
def rankOne : Set (PS (Fin 2 × σ)) :=
  {P | ∀ i j, P.rep (0, i) * P.rep (1, j) = P.rep (0, j) * P.rep (1, i)}

omit [Fintype σ] in
theorem isClosed_rankOne : IsClosed (rankOne (σ := σ)) := by
  have : rankOne (σ := σ) = ⋂ i : σ, ⋂ j : σ, {P : PS (Fin 2 × σ) | MvPolynomial.eval P.rep
      (MvPolynomial.X (0, i) * MvPolynomial.X (1, j) -
        MvPolynomial.X (0, j) * MvPolynomial.X (1, i)) = 0} := by
    ext P
    simp [rankOne, sub_eq_zero]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_setOf_eval_eq_zero' (n := 2) ?_
  exact ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
    ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))

theorem range_gaProdι :
    Set.range E.gaProdι = Subtype.val '' (proj0 ⁻¹' Set.range E.ι) ∩ rankOne := by
  ext P
  constructor
  · rintro ⟨⟨z, x⟩, rfl⟩
    obtain ⟨c, hc⟩ := E.exists_rep_gaProdι z x
    have hrow : (fun i => (E.gaProdι (z, x)).rep (0, i)) = (c : ℂ) • (E.ι x).rep := by
      funext i
      simp [hc, segre]
    have hne : (fun i => (E.gaProdι (z, x)).rep (0, i)) ≠ 0 := by
      rw [hrow]
      exact smul_ne_zero c.ne_zero (PS.rep_ne_zero' _)
    refine ⟨⟨⟨_, hne⟩, ⟨x, ?_⟩, rfl⟩, ?_⟩
    · show E.ι x = PS.mk _ hne
      conv_lhs => rw [← PS.mk_rep' (E.ι x)]
      rw [PS.mk_eq_mk_iff']
      refine ⟨c⁻¹, ?_⟩
      rw [hrow, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    · intro i j
      simp only [hc, segre, Pi.smul_apply, smul_eq_mul]
      simp
      ring
  · rintro ⟨⟨⟨P, hP⟩, ⟨x, hx⟩, rfl⟩, hr⟩
    change P ∈ rankOne at hr
    change E.ι x = PS.mk _ hP at hx
    change P ∈ Set.range E.gaProdι
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hP
    simp only [Pi.zero_apply] at hi₀
    obtain ⟨z, hz⟩ : ∃ z, z = P.rep (1, i₀) / P.rep (0, i₀) := ⟨_, rfl⟩
    have hw : P.rep = segre z (fun i => P.rep (0, i)) := by
      funext k
      rcases k with ⟨k, i⟩
      fin_cases k
      · simp [segre]
      · simp only [segre, Fin.mk_one, one_ne_zero, ↓reduceIte]
        rw [hz, div_mul_eq_mul_div, eq_div_iff hi₀]
        linear_combination hr i₀ i
    obtain ⟨μ, hμ⟩ := PS.exists_rep_eq_smul' hx.symm
    refine ⟨(z, x), ?_⟩
    rw [gaProdι_eq_mk]
    conv_rhs => rw [← PS.mk_rep' P]
    rw [PS.mk_eq_mk_iff']
    refine ⟨μ, ?_⟩
    simp only
    rw [hμ, Units.smul_def, Units.smul_def, segre_smul, ← hw]

theorem gaProdι_isLocallyClosed : IsLocallyClosed (Set.range E.gaProdι) := by
  rw [range_gaProdι]
  refine IsLocallyClosed.inter ?_ isClosed_rankOne.isLocallyClosed
  refine (E.isLocallyClosed.preimage continuous_proj0).image
    Topology.IsInducing.subtypeVal ?_
  rw [Subtype.range_coe]
  exact isOpen_rowZeroNe.isLocallyClosed

/-- `𝔾_a × E` as an embedded group variety (Segre embedding). -/
noncomputable def gaProd : ProjGroup (Fin 2 × σ) where
  G := ℂ × E.G
  ι := E.gaProdι
  injective := E.gaProdι_injective
  isLocallyClosed := E.gaProdι_isLocallyClosed
  isIrreducible := E.gaProdι_isIrreducible
  addLaw := E.gaProdι_addLaw
  negLaw := E.gaProdι_negLaw

omit [Fintype σ] in
/-- Along a line `z ↦ [(1, z) ⊗ u]`, a closed set is met in a finite set or everywhere. -/
theorem line_preimage_closed (u : σ → ℂ) (hu : u ≠ 0) {Z : Set (PS (Fin 2 × σ))}
    (hZ : IsClosed Z) :
    {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ Z} = Set.univ ∨
      {z : ℂ | PS.mk (segre z u) (segre_ne_zero z hu) ∈ Z}.Finite := by
  rcases line_preimage_open u hu hZ.isOpen_compl with h | h
  · left
    ext z
    simp only [Set.mem_univ, iff_true]
    by_contra hz
    exact (Set.eq_empty_iff_forall_notMem.mp h) z hz
  · right
    refine h.subset fun z hz hz' => hz' hz

/-- A finite subgroup of `ℂ` is trivial. -/
theorem eq_zero_of_finite_addSubgroup (F : AddSubgroup ℂ) (hF : (F : Set ℂ).Finite) {z : ℂ}
    (hz : z ∈ F) : z = 0 := by
  have : Finite F := hF.to_subtype
  obtain ⟨n, hn, hnz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isOfFinAddOrder_of_finite (⟨z, hz⟩ : F))
  have h := congrArg Subtype.val hnz
  simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')

/-- **No algebraic homomorphisms from an abelian variety to `𝔾_a`.** An algebraic subgroup
of `𝔾_a × E` meeting `𝔾_a × 0` only in `0` has finite projection to `𝔾_a`: its identity
component is the graph of an algebraic homomorphism from an abelian subvariety to `𝔾_a`,
which is zero (rigidity; Mumford, *Abelian Varieties*, §4 Cor. 1, or Liouville on the
compact `ℂ^g/Λ` via S4a). This is the only genuinely geometric input of the structure
lemma. -/
theorem finite_fst_of_inter_eq_bot (hE : E.IsAbelian) (H : AddSubgroup (ℂ × E.G))
    (hH : E.gaProd.IsAlgSubgroup H) (hinj : ∀ p ∈ H, p.2 = 0 → p.1 = 0) :
    (Prod.fst '' (H : Set (ℂ × E.G))).Finite := by
  sorry

/-- **Structure lemma** for algebraic subgroups of `𝔾_a × E`, `E` simple. -/
theorem eq_prod_of_infinite_fst (hE : E.IsSimple) (H : AddSubgroup (ℂ × E.G))
    (hH : E.gaProd.IsAlgSubgroup H) (hne : H ≠ ⊤)
    (hinf : (Prod.fst '' (H : Set (ℂ × E.G))).Infinite) :
    ∃ B : AddSubgroup E.G, (B : Set E.G).Finite ∧ H = (⊤ : AddSubgroup ℂ).prod B := by
  obtain ⟨Z, hZ, hHZ⟩ := hH
  have hmem : ∀ p : ℂ × E.G, p ∈ H ↔ E.gaProdι p ∈ Z := by
    intro p
    constructor
    · intro hp
      exact (hHZ.subset ⟨p, hp, rfl⟩).2
    · intro hp
      obtain ⟨q, hq, hqp⟩ := hHZ.symm.subset ⟨⟨p, rfl⟩, hp⟩
      rwa [E.gaProdι_injective hqp] at hq
  -- the subgroup `F₀ = {z | (z, 0) ∈ H}` is all of `ℂ`
  let F₀ : AddSubgroup ℂ := H.comap (AddMonoidHom.inl ℂ E.G)
  have hF₀ : ∀ z, z ∈ F₀ ↔ E.gaProdι (z, 0) ∈ Z := fun z => hmem (z, 0)
  have hall : ∀ z : ℂ, (z, (0 : E.G)) ∈ H := by
    rcases line_preimage_closed _ (PS.rep_ne_zero' (E.ι 0)) hZ with h | h
    · intro z
      exact (hmem _).mpr (h.symm.subset (Set.mem_univ z))
    · exfalso
      have hfin : (F₀ : Set ℂ).Finite := h.subset fun z hz => (hF₀ z).mp hz
      refine hinf (E.finite_fst_of_inter_eq_bot hE.1 H ⟨Z, hZ, hHZ⟩ fun p hp hp2 => ?_)
      refine eq_zero_of_finite_addSubgroup F₀ hfin ?_
      show (p.1, (0 : E.G)) ∈ H
      rw [← hp2]
      exact hp
  -- hence `H = ℂ × K` with `K = {x | (0, x) ∈ H}`
  let K : AddSubgroup E.G := H.comap (AddMonoidHom.inr ℂ E.G)
  have hHK : H = (⊤ : AddSubgroup ℂ).prod K := by
    ext ⟨z, x⟩
    simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and]
    constructor
    · intro h
      have := H.sub_mem h (hall z)
      simpa [K] using this
    · intro h
      have h' : ((0 : ℂ), x) ∈ H := h
      simpa using H.add_mem h' (hall z)
  have hKalg : E.IsAlgSubgroup K := by
    refine ⟨segreAt 0 ⁻¹' Z, hZ.preimage (continuous_segreAt 0), ?_⟩
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hmem (0, x)).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hmem (0, x)).mpr hx, rfl⟩
  rcases hE.2 K hKalg with hK | hK
  · exact ⟨K, hK, hHK⟩
  · exfalso
    apply hne
    rw [hHK, hK]
    exact AddSubgroup.top_prod_top

theorem dim_gaProd_prod (B : AddSubgroup E.G) (hB : (B : Set E.G).Finite) :
    PS.dim (E.gaProdι '' ((⊤ : AddSubgroup ℂ).prod B : Set (ℂ × E.G))) = 1 := by
  sorry

theorem card_le_deg_gaProd_prod (B : AddSubgroup E.G) (hB : (B : Set E.G).Finite) :
    ((B : Set E.G).ncard : ℝ) ≤
      PS.deg (E.gaProdι '' ((⊤ : AddSubgroup ℂ).prod B : Set (ℂ × E.G))) := by
  sorry

end ProjGroup

end Masser