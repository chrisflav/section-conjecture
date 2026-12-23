import masser.Scaffold.S4.Uniformization
import proofs.S6a.Bounds

/-!
# S5b. The vanishing ideal of an irreducible set and its transcendence degree

For an irreducible `S ⊆ ℙ^σ(ℂ)` the homogeneous vanishing ideal `P = I(S)` is prime, and
`hilbertFn S = hf P`. Graded Noether normalization gives `r + 1` linear forms that are
algebraically independent modulo `P`, with `hf P ν ≤ e · (ν + r).choose r` (Chardin). So
`dim S ≤ r` and the transcendence degree of `ℂ[X_σ]/P` is at least `dim S + 1`.

The image of a linear form not vanishing on `S` is transcendental in `ℂ[X_σ]/P`: an
algebraic element of a `ℂ`-domain is a root of a split polynomial, so it would be a constant
`λ`, and `ℓ₀ - λ` vanishes at all multiples of a point of `S`.
-/

open MvPolynomial

namespace Masser.S5b

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra FractionRing.liftAlgebra

open Masser.Hilbert

set_option synthInstance.maxHeartbeats 200000 in
/-- `prime_bounds` (upper bound only), with the Noether forms. -/
theorem noether_upper {σ k : Type*} [Fintype σ] [Field k] [IsAlgClosed k] [CharZero k]
    (P : Ideal (MvPolynomial σ k)) (hP : P.IsPrime)
    (hhom : P.IsHomogeneous (homogeneousSubmodule σ k)) (hX : ∃ i, X i ∉ P) :
    ∃ r e : ℕ, ∃ ℓ : Fin (r + 1) → MvPolynomial σ k,
      (∀ q : MvPolynomial (Fin (r + 1)) k, aeval ℓ q ∈ P → q = 0) ∧
      ∀ ν, hf P ν ≤ e * (ν + r).choose r := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨m, ℓ, hℓ, hind, hint⟩ := exists_noether P hhom hP.ne_top
  obtain _ | r := m
  · exact (noether_pos P hhom hX hint).elim
  let A := MvPolynomial σ k ⧸ P
  let : Algebra (MvPolynomial (Fin (r + 1)) k) A := (nnMap P ℓ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin (r + 1)) k) A :=
    IsScalarTower.of_algebraMap_eq fun c => ((nnMap P ℓ).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin (r + 1)) k) A := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro q hq
    exact hind q (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have : Algebra.IsIntegral (MvPolynomial (Fin (r + 1)) k) A := ⟨hint⟩
  have : Algebra.FiniteType (MvPolynomial (Fin (r + 1)) k) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ A
  have : Module.Finite (MvPolynomial (Fin (r + 1)) k) A := Algebra.IsIntegral.finite
  let θ : A ≃+* A := (scaleQuot P hhom).toRingEquiv
  have hθ : ∀ b : MvPolynomial (Fin (r + 1)) k, θ (algebraMap _ A b) =
      algebraMap _ A (scale (Fin (r + 1)) 2 b) := by
    intro b
    change scaleQuot P hhom (Ideal.Quotient.mk P (aeval ℓ b)) =
      Ideal.Quotient.mk P (aeval ℓ (scale (Fin (r + 1)) 2 b))
    rw [scaleQuot_mk, scale_aeval hℓ]
  obtain ⟨u, -, hu⟩ := exists_primitive (r := r) (Aν P 1) (adjoin_Aν_one P)
  refine ⟨r, Module.finrank (FractionRing (MvPolynomial (Fin (r + 1)) k)) (FractionRing A),
    ℓ, hind, fun ν => ?_⟩
  rw [← finrank_Aν]
  refine finrank_le_of_scale θ hθ hu (Aν P ν) ν fun a ha => ?_
  have h1 : scaleQuot P hhom a = (2 : k) ^ ν • a := scaleQuot_of_mem P hhom ha
  refine h1.trans ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, MvPolynomial.algebraMap_eq,
    ← smul_eq_C_mul]
  rfl

variable {σ : Type} [Fintype σ]

open PS

/-- The homogeneous vanishing ideal of `S`. -/
def vanishingIdeal (S : Set (PS σ)) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span {p | ∃ n, p.IsHomogeneous n ∧ ∀ x ∈ S, eval x.rep p = 0}

omit [Fintype σ] in
lemma mem_vanishing {S : Set (PS σ)} {ν : ℕ} {p : homogeneousSubmodule σ ℂ ν} :
    p ∈ vanishing S ν ↔ ∀ x ∈ S, eval x.rep (p : MvPolynomial σ ℂ) = 0 := by
  simp [vanishing, Submodule.mem_iInf, evalLin]

omit [Fintype σ] in
/-- Elements of `I(S)` vanish at all multiples of the representatives of points of `S`. -/
lemma eval_smul_eq_zero {S : Set (PS σ)} {p : MvPolynomial σ ℂ} (hp : p ∈ vanishingIdeal S)
    {x : PS σ} (hx : x ∈ S) (c : ℂ) : eval (c • x.rep) p = 0 := by
  have : vanishingIdeal S ≤ RingHom.ker (eval (c • x.rep)) :=
    Ideal.span_le.mpr fun q ⟨_, hq, hq0⟩ => by
      change eval (c • x.rep) q = 0
      rw [eval_smul_of_isHomogeneous hq, hq0 x hx, mul_zero]
  exact this hp

omit [Fintype σ] in
lemma eval_eq_zero_of_mem {S : Set (PS σ)} {p : MvPolynomial σ ℂ} (hp : p ∈ vanishingIdeal S)
    {x : PS σ} (hx : x ∈ S) : eval x.rep p = 0 := by
  simpa using eval_smul_eq_zero hp hx 1

omit [Fintype σ] in
lemma mem_vanishingIdeal_of_isHomogeneous {S : Set (PS σ)} {p : MvPolynomial σ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (h : ∀ x ∈ S, eval x.rep p = 0) : p ∈ vanishingIdeal S :=
  Ideal.subset_span ⟨n, hp, h⟩

omit [Fintype σ] in
lemma hilbertFn_eq_hf (S : Set (PS σ)) : hilbertFn S = hf (vanishingIdeal S) := by
  funext ν
  have : homogPart (vanishingIdeal S) ν = vanishing S ν := by
    ext p
    rw [mem_homogPart, mem_vanishing]
    exact ⟨fun h x hx => eval_eq_zero_of_mem h hx,
      fun h => mem_vanishingIdeal_of_isHomogeneous p.2 h⟩
  rw [hilbertFn, hf, this]

omit [Fintype σ] in
lemma isHomogeneous_vanishingIdeal (S : Set (PS σ)) :
    (vanishingIdeal S).IsHomogeneous (homogeneousSubmodule σ ℂ) :=
  Ideal.homogeneous_span _ _ fun _ ⟨n, hn, _⟩ => ⟨n, (mem_homogeneousSubmodule n _).mpr hn⟩

omit [Fintype σ] in
lemma mem_zeroLocus_singleton {p : MvPolynomial σ ℂ} {x : PS σ} :
    x ∈ zeroLocus {p} ↔ eval x.rep p = 0 := by
  simp [zeroLocus]

omit [Fintype σ] in
lemma isClosed_zeroLocus_singleton {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    IsClosed (zeroLocus {p}) := by
  rw [← isOpen_compl_iff]
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, n, hp, ?_⟩
  ext x
  simp [zeroLocus]

lemma exists_rep_ne_zero (x : PS σ) : ∃ i, x.rep i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact Projectivization.rep_nonzero (show Projectivization ℂ (σ → ℂ) from x) (funext h)

omit [Fintype σ] in
lemma X_notMem_vanishingIdeal {S : Set (PS σ)} {x : PS σ} (hx : x ∈ S) {i : σ}
    (hi : x.rep i ≠ 0) : X i ∉ vanishingIdeal S := fun h =>
  hi (by simpa using eval_eq_zero_of_mem h hx)

omit [Fintype σ] in
lemma eval_eq_zero_of_mul {S : Set (PS σ)} (hS : IsPreirreducible S) {p q : MvPolynomial σ ℂ}
    {m n : ℕ} (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) (hne : ¬S ⊆ zeroLocus {p})
    (h : ∀ x ∈ S, eval x.rep (p * q) = 0) : ∀ x ∈ S, eval x.rep q = 0 := by
  have hsub : S ⊆ zeroLocus {p} ∪ zeroLocus {q} := fun x hx => by
    have := h x hx
    rw [map_mul, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact Or.inl (mem_zeroLocus_singleton.mpr h1)
    · exact Or.inr (mem_zeroLocus_singleton.mpr h1)
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hS) _ _
    (isClosed_zeroLocus_singleton hp) (isClosed_zeroLocus_singleton hq) hsub with h1 | h1
  · exact absurd h1 hne
  · exact fun x hx => mem_zeroLocus_singleton.mp (h1 hx)

lemma isPrime_vanishingIdeal {S : Set (PS σ)} (hS : IsIrreducible S) :
    (vanishingIdeal S).IsPrime := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := exists_rep_ne_zero x
  refine Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem
    (isHomogeneous_vanishingIdeal S) ?_ ?_
  · exact fun h => X_notMem_vanishingIdeal hx hi (h ▸ Submodule.mem_top)
  · rintro p q ⟨m, hm⟩ ⟨n, hn⟩ hpq
    rw [mem_homogeneousSubmodule] at hm hn
    by_cases hp : S ⊆ zeroLocus {p}
    · exact Or.inl (mem_vanishingIdeal_of_isHomogeneous hm fun x hx =>
        mem_zeroLocus_singleton.mp (hp hx))
    · exact Or.inr (mem_vanishingIdeal_of_isHomogeneous hn (eval_eq_zero_of_mul
        hS.isPreirreducible hm hn hp fun x hx => eval_eq_zero_of_mem hpq hx))

/-- `(ν + r).choose r ≤ (r + 1)^r (ν + 1)^r`. -/
lemma choose_le (ν r : ℕ) : (ν + r).choose r ≤ (r + 1) ^ r * (ν + 1) ^ r := by
  rw [← mul_pow]
  refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ r)
  nlinarith

/-- For irreducible `S`: `r + 1` forms algebraically independent modulo `I(S)`, with
`dim S ≤ r`. -/
theorem exists_independent_forms {S : Set (PS σ)} (hS : IsIrreducible S) :
    ∃ r : ℕ, dim S ≤ r ∧ ∃ ℓ : Fin (r + 1) → MvPolynomial σ ℂ,
      ∀ q : MvPolynomial (Fin (r + 1)) ℂ, aeval ℓ q ∈ vanishingIdeal S → q = 0 := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := exists_rep_ne_zero x
  obtain ⟨r, e, ℓ, hind, hup⟩ := noether_upper (vanishingIdeal S) (isPrime_vanishingIdeal hS)
    (isHomogeneous_vanishingIdeal S) ⟨i, X_notMem_vanishingIdeal hx hi⟩
  refine ⟨r, Nat.sInf_le ⟨e * (r + 1) ^ r, fun ν => ?_⟩, ℓ, hind⟩
  rw [hilbertFn_eq_hf]
  have h := (hup ν).trans (Nat.mul_le_mul_left e (choose_le ν r))
  calc (hf (vanishingIdeal S) ν : ℝ) ≤ ((e * ((r + 1) ^ r * (ν + 1) ^ r) : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = e * (r + 1) ^ r * ((ν : ℝ) + 1) ^ r := by push_cast; ring

/-- The image of a linear form not vanishing on `S` is transcendental modulo `I(S)`. -/
theorem transcendental_mk {S : Set (PS σ)} (hS : IsIrreducible S) {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous 1) {x : PS σ} (hx : x ∈ S) (hpx : eval x.rep p ≠ 0) :
    Transcendental ℂ (Ideal.Quotient.mk (vanishingIdeal S) p) := by
  have := isPrime_vanishingIdeal hS
  set A := MvPolynomial σ ℂ ⧸ vanishingIdeal S
  rintro ⟨f, hf0, hf⟩
  rw [(IsAlgClosed.splits f).eq_prod_roots, map_mul, Polynomial.aeval_C, map_multiset_prod,
    Multiset.map_map] at hf
  rcases mul_eq_zero.mp hf with h | h
  · exact hf0 (Polynomial.leadingCoeff_eq_zero.mp
      ((algebraMap ℂ A).injective (h.trans (map_zero _).symm)))
  · obtain ⟨c, -, hc⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
    simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hc
    have hmem : p - C c ∈ vanishingIdeal S := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact hc
    have h0 := eval_smul_eq_zero hmem hx 0
    have h1 := eval_smul_eq_zero hmem hx 1
    rw [map_sub, eval_C, eval_smul_of_isHomogeneous hp, zero_pow one_ne_zero, zero_mul,
      zero_sub, neg_eq_zero] at h0
    rw [map_sub, eval_C, one_smul, h0, sub_zero] at h1
    exact hpx h1

end

end Masser.S5b
