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

omit [Fintype σ] in
theorem aeval_lineG_comp_zero (u : σ → ℂ) (q : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (lineG u) (MvPolynomial.rename (fun i : σ => ((0 : Fin 2), i)) q) =
      Polynomial.C (MvPolynomial.eval u q) := by
  rw [MvPolynomial.aeval_rename]
  have : (lineG u ∘ fun i : σ => ((0 : Fin 2), i)) = fun i => Polynomial.C (u i) := by
    funext i
    simp [lineG]
  rw [this, MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

/-- The finite union of lines `ℂ × T`. -/
def lineSet (T : Finset E.G) : Set (PS (Fin 2 × σ)) :=
  E.gaProdι '' (Set.univ ×ˢ (T : Set E.G))

/-- Restriction of forms of degree `ν` to the lines, as coefficient vectors in `z`. -/
noncomputable def restr (T : Finset E.G) (ν : ℕ) :
    homogeneousSubmodule (Fin 2 × σ) ℂ ν →ₗ[ℂ] (T → Fin (ν + 1) → ℂ) :=
  LinearMap.pi fun b => LinearMap.pi fun m => (Polynomial.lcoeff ℂ (m : ℕ)) ∘ₗ
    (MvPolynomial.aeval (lineG (E.ι b).rep)).toLinearMap ∘ₗ
      (homogeneousSubmodule (Fin 2 × σ) ℂ ν).subtype

theorem restr_apply (T : Finset E.G) (ν : ℕ) (p : homogeneousSubmodule (Fin 2 × σ) ℂ ν)
    (b : T) (m : Fin (ν + 1)) :
    E.restr T ν p b m = (MvPolynomial.aeval (lineG (E.ι b).rep) p.1).coeff m := rfl

theorem vanishing_lineSet (T : Finset E.G) (ν : ℕ) :
    PS.vanishing (E.lineSet T) ν = LinearMap.ker (E.restr T ν) := by
  ext p
  have hp : (p : MvPolynomial (Fin 2 × σ) ℂ).IsHomogeneous ν := p.2
  have key : ∀ (z : ℂ) (b : E.G), MvPolynomial.aeval (E.gaProdι (z, b)).rep p.1 = 0 ↔
      MvPolynomial.eval (segre z (E.ι b).rep) p.1 = 0 := by
    intro z b
    obtain ⟨c, hc⟩ := E.exists_rep_gaProdι z b
    show MvPolynomial.eval _ p.1 = 0 ↔ _
    rw [hc, eval_smul_of_isHomogeneous' hp, mul_eq_zero,
      or_iff_right (pow_ne_zero _ c.ne_zero)]
  have key2 : ∀ b : E.G, (∀ z : ℂ, MvPolynomial.eval (segre z (E.ι b).rep) p.1 = 0) ↔
      ∀ m : Fin (ν + 1), (MvPolynomial.aeval (lineG (E.ι b).rep) p.1).coeff m = 0 := by
    intro b
    constructor
    · intro h m
      have h0 : MvPolynomial.aeval (lineG (E.ι b).rep) p.1 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
        convert Set.infinite_univ (α := ℂ)
        ext z
        simp [Polynomial.IsRoot, eval_aeval_lineG, h z]
      rw [h0, Polynomial.coeff_zero]
    · intro h z
      have h0 : MvPolynomial.aeval (lineG (E.ι b).rep) p.1 = 0 := by
        ext n
        rw [Polynomial.coeff_zero]
        by_cases hn : n ≤ ν
        · exact h ⟨n, Nat.lt_succ_of_le hn⟩
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            ((natDegree_aeval_lineG_le _ hp).trans_lt (not_le.mp hn))
      rw [← eval_aeval_lineG, h0, Polynomial.eval_zero]
  simp only [PS.vanishing, Submodule.mem_iInf, LinearMap.mem_ker, PS.evalLin,
    LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply]
  constructor
  · intro h
    funext b m
    rw [restr_apply]
    refine (key2 b).mp (fun z => (key z b).mp ?_) m
    exact h _ ⟨(z, b), ⟨Set.mem_univ _, b.2⟩, rfl⟩
  · intro h x hx
    obtain ⟨⟨z, b⟩, ⟨-, hb⟩, rfl⟩ := hx
    refine (key z b).mpr ((key2 b).mpr (fun m => ?_) z)
    have := congrFun (congrFun h ⟨b, hb⟩) m
    rwa [restr_apply] at this

theorem hilbertFn_lineSet (T : Finset E.G) (ν : ℕ) :
    PS.hilbertFn (E.lineSet T) ν = Module.finrank ℂ (LinearMap.range (E.restr T ν)) := by
  rw [PS.hilbertFn, vanishing_lineSet]
  exact (LinearMap.quotKerEquivRange _).finrank_eq

theorem hilbertFn_lineSet_le (T : Finset E.G) (ν : ℕ) :
    PS.hilbertFn (E.lineSet T) ν ≤ #T * (ν + 1) := by
  rw [hilbertFn_lineSet]
  refine (Submodule.finrank_le _).trans (le_of_eq ?_)
  rw [Module.finrank_pi_fintype]
  simp

omit [Fintype σ] in
/-- Two distinct points are separated by a linear form. -/
theorem exists_sep {u v : σ → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : PS.mk u hu ≠ PS.mk v hv) :
    ∃ ℓ : MvPolynomial σ ℂ, ℓ.IsHomogeneous 1 ∧ MvPolynomial.eval v ℓ = 0 ∧
      MvPolynomial.eval u ℓ ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hj
  by_contra hcon
  push Not at hcon
  have hi : ∀ i, v j * u i - v i * u j = 0 := by
    intro i
    have := hcon (MvPolynomial.C (v j) * MvPolynomial.X i - MvPolynomial.C (v i) * MvPolynomial.X j)
      (((MvPolynomial.isHomogeneous_X ℂ i).C_mul _).sub
        ((MvPolynomial.isHomogeneous_X ℂ j).C_mul _)) (by simp; ring)
    simpa using this
  have huj : u j ≠ 0 := by
    intro h0
    apply hu
    funext i
    have := hi i
    rw [h0, mul_zero, sub_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hj
  apply h
  rw [PS.mk_eq_mk_iff']
  refine ⟨Units.mk0 (u j / v j) (div_ne_zero huj hj), funext fun i => ?_⟩
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  have := hi i
  field_simp
  linear_combination -this

theorem le_hilbertFn_lineSet (T : Finset E.G) (ν : ℕ) (hν : #T - 1 ≤ ν) :
    #T * (ν + 1 - (#T - 1)) ≤ PS.hilbertFn (E.lineSet T) ν := by
  classical
  set e := #T - 1
  -- separating forms
  have hsep : ∀ b b' : E.G, b ≠ b' → ∃ ℓ : MvPolynomial σ ℂ, ℓ.IsHomogeneous 1 ∧
      MvPolynomial.eval (E.ι b').rep ℓ = 0 ∧ MvPolynomial.eval (E.ι b).rep ℓ ≠ 0 := by
    intro b b' hbb'
    refine exists_sep (PS.rep_ne_zero' _) (PS.rep_ne_zero' _) ?_
    rw [PS.mk_rep', PS.mk_rep']
    exact fun h => hbb' (E.injective h)
  choose L hLh hL0 hL1 using hsep
  let G : E.G → MvPolynomial σ ℂ := fun b =>
    ∏ b' ∈ (T.erase b).attach, L b b'.1 (Ne.symm (Finset.ne_of_mem_erase b'.2))
  have hGh : ∀ b ∈ T, (G b).IsHomogeneous e := by
    intro b hb
    have := MvPolynomial.IsHomogeneous.prod (T.erase b).attach
      (fun b' => L b b'.1 (Ne.symm (Finset.ne_of_mem_erase b'.2))) (fun _ => 1)
      (fun b' _ => hLh _ _ _)
    simpa [e, Finset.card_attach, Finset.card_erase_of_mem hb] using this
  have hG1 : ∀ b, MvPolynomial.eval (E.ι b).rep (G b) ≠ 0 := by
    intro b
    simp only [G, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b' _ => hL1 _ _ _
  have hG0 : ∀ b b', b' ∈ T → b' ≠ b → MvPolynomial.eval (E.ι b').rep (G b) = 0 := by
    intro b b' hb' hne
    simp only [G, map_prod]
    exact Finset.prod_eq_zero (i := ⟨b', Finset.mem_erase.mpr ⟨hne, hb'⟩⟩)
      (Finset.mem_attach _ _) (hL0 _ _ _)
  choose ib hib using fun b : E.G => Function.ne_iff.mp (PS.rep_ne_zero' (E.ι b))
  -- the test forms
  let P : T → Fin (ν + 1 - e) → MvPolynomial (Fin 2 × σ) ℂ := fun b m =>
    MvPolynomial.rename (fun i : σ => ((0 : Fin 2), i)) (G b) *
      MvPolynomial.X (0, ib b) ^ (ν - e - m) * MvPolynomial.X (1, ib b) ^ (m : ℕ)
  have hP : ∀ b m, (P b m).IsHomogeneous ν := by
    intro b m
    have h1 := ((hGh b b.2).rename_isHomogeneous (f := fun i : σ => ((0 : Fin 2), i))).mul
      ((MvPolynomial.isHomogeneous_X ℂ ((0 : Fin 2), ib b)).pow (ν - e - m))
    have h2 := h1.mul ((MvPolynomial.isHomogeneous_X ℂ ((1 : Fin 2), ib b)).pow m)
    have hm := m.2
    convert h2 using 1
    omega
  have hval : ∀ (b : T) (m : Fin (ν + 1 - e)) (b' : E.G),
      MvPolynomial.aeval (lineG (E.ι b').rep) (P b m) =
        Polynomial.C (MvPolynomial.eval (E.ι b').rep (G b) * (E.ι b').rep (ib b) ^ (ν - e - m) *
          (E.ι b').rep (ib b) ^ (m : ℕ)) * Polynomial.X ^ (m : ℕ) := by
    intro b m b'
    simp only [P, map_mul, map_pow, aeval_lineG_comp_zero, MvPolynomial.aeval_X, lineG]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_pow]
    ring
  let v : T × Fin (ν + 1 - e) → LinearMap.range (E.restr T ν) := fun bm =>
    ⟨E.restr T ν ⟨P bm.1 bm.2, hP bm.1 bm.2⟩, LinearMap.mem_range_self _ _⟩
  have hv : LinearIndependent ℂ v := by
    refine LinearIndependent.of_comp (LinearMap.range (E.restr T ν)).subtype ?_
    refine Fintype.linearIndependent_iff.mpr fun g hg bm => ?_
    obtain ⟨b, m⟩ := bm
    have hm : (m : ℕ) < ν + 1 := by have := m.2; omega
    have h := congrFun (congrFun hg b) ⟨m, hm⟩
    simp only [Function.comp_apply, Submodule.coe_subtype, v, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, restr_apply, hval,
      Polynomial.coeff_C_mul_X_pow] at h
    rw [Finset.sum_eq_single (b, m)] at h
    · simp only [↓reduceIte] at h
      refine (mul_eq_zero.mp h).resolve_right ?_
      exact mul_ne_zero (mul_ne_zero (hG1 b) (pow_ne_zero _ (hib b)))
        (pow_ne_zero _ (hib b))
    · rintro ⟨b', m'⟩ - hne
      by_cases hmm : (m : ℕ) = m'
      · have hbb : b' ≠ b := by
          intro h'
          apply hne
          rw [h', Fin.ext hmm.symm]
        simp only [hmm, ↓reduceIte]
        rw [hG0 b' b b.2 (fun h' => hbb (Subtype.ext h'.symm))]
        ring
      · simp only [hmm, ↓reduceIte, mul_zero]
    · simp
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at this
  rw [hilbertFn_lineSet]
  exact this


end Masser.ProjGroup
