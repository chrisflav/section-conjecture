import proofs.S7.Subgroups
import proofs.S7.Elimination
import proofs.S7b.Components

/-!
# Rigidity: no algebraic homomorphism from a subgroup of `A` onto an infinite subgroup of `𝔾_a`

We work in `ℙ¹ × ℙ^σ ⊆ ℙ^(Fin 2 × σ)` (Segre). For `W ⊆ ℙ^σ` let `ℙ¹ × W` be its Segre image
(`prodSet W`); it is closed if `W` is, irreducible if `W` is, and of dimension at most
`dim W + 1`.
-/

open MvPolynomial

namespace Masser.Rig

noncomputable section

section Tens

variable {σ : Type}

/-- The tensor product `v ⊗ u`. -/
def tens (v : Fin 2 → ℂ) (u : σ → ℂ) : Fin 2 × σ → ℂ := fun k => v k.1 * u k.2

theorem tens_apply (v : Fin 2 → ℂ) (u : σ → ℂ) (k : Fin 2 × σ) :
    tens v u k = v k.1 * u k.2 := rfl

theorem tens_ne_zero {v : Fin 2 → ℂ} {u : σ → ℂ} (hv : v ≠ 0) (hu : u ≠ 0) :
    tens v u ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact fun h => mul_ne_zero hk hi (congrFun h (k, i))

theorem tens_smul (a b : ℂ) (v : Fin 2 → ℂ) (u : σ → ℂ) :
    tens (a • v) (b • u) = (a * b) • tens v u := by
  funext k
  simp only [tens, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Segre point `[v ⊗ u]`. -/
def pt (v : PS (Fin 2)) (x : PS σ) : PS (Fin 2 × σ) :=
  PS.mk (tens v.rep x.rep) (tens_ne_zero (PS.rep_ne_zero v) (PS.rep_ne_zero x))

theorem pt_mk {v : Fin 2 → ℂ} (hv : v ≠ 0) {u : σ → ℂ} (hu : u ≠ 0) :
    pt (PS.mk v hv) (PS.mk u hu) = PS.mk (tens v u) (tens_ne_zero hv hu) := by
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (rfl : PS.mk v hv = PS.mk v hv)
  obtain ⟨b, hb⟩ := PS.exists_rep_eq_smul (rfl : PS.mk u hu = PS.mk u hu)
  unfold pt
  rw [PS.mk_eq_mk_iff]
  refine ⟨a * b, ?_⟩
  simp only [ha, hb, Units.smul_def, tens_smul, Units.val_mul]

theorem exists_rep_pt (v : PS (Fin 2)) (x : PS σ) :
    ∃ c : ℂˣ, (pt v x).rep = c • tens v.rep x.rep :=
  PS.exists_rep_eq_smul rfl

/-- The point at infinity `[0 : 1]` of `ℙ¹`. -/
def infty : PS (Fin 2) := PS.mk (![0, 1] : Fin 2 → ℂ) fun h => by
  have := congrFun h (1 : Fin 2)
  simp at this

/-- The finite point `[1 : z]` of `ℙ¹`. -/
def fin (z : ℂ) : PS (Fin 2) := PS.mk (![1, z] : Fin 2 → ℂ) fun h => by
  have := congrFun h (0 : Fin 2)
  simp at this

theorem rep_zero_eq_zero_iff (v : PS (Fin 2)) : v.rep 0 = 0 ↔ v = infty := by
  constructor
  · intro h0
    have h1 : v.rep 1 ≠ 0 := by
      intro h1
      apply PS.rep_ne_zero v
      funext k
      fin_cases k
      · exact h0
      · exact h1
    conv_lhs => rw [← PS.mk_rep v]
    unfold infty
    rw [PS.mk_eq_mk_iff]
    refine ⟨Units.mk0 _ h1, ?_⟩
    funext k
    fin_cases k <;> simp [h0]
  · rintro rfl
    obtain ⟨c, hc⟩ := PS.exists_rep_eq_smul (x := infty) rfl
    rw [hc]
    simp

theorem eq_infty_or_fin (v : PS (Fin 2)) : v = infty ∨ ∃ z, v = fin z := by
  by_cases h0 : v.rep 0 = 0
  · exact Or.inl ((rep_zero_eq_zero_iff v).mp h0)
  · refine Or.inr ⟨v.rep 1 / v.rep 0, ?_⟩
    conv_lhs => rw [← PS.mk_rep v]
    unfold fin
    rw [PS.mk_eq_mk_iff]
    refine ⟨Units.mk0 _ h0, ?_⟩
    funext k
    fin_cases k
    · simp
    · simp [mul_div_cancel₀ _ h0]

theorem fin_ne_infty (z : ℂ) : fin z ≠ infty := by
  intro h
  rw [← rep_zero_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := PS.exists_rep_eq_smul (x := fin z) rfl
  rw [hc] at h
  simp at h

theorem fin_injective : Function.Injective fin := by
  intro z w h
  unfold fin at h
  obtain ⟨c, hc⟩ := (PS.mk_eq_mk_iff _ _).mp h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  rw [h0, one_mul] at h1
  exact h1.symm

end Tens

/-! ### Continuity -/

theorem mk_congr {α : Type} {v w : α → ℂ} (h : v = w) (hv : v ≠ 0) (hw : w ≠ 0) :
    PS.mk v hv = PS.mk w hw := by
  subst h
  rfl

theorem continuous_of_linear {α β : Type} (g : β → MvPolynomial α ℂ)
    (hg : ∀ k, (g k).IsHomogeneous 1) (F : PS α → PS β)
    (hF : ∀ x, ∃ h, F x = PS.mk (fun k => eval x.rep (g k)) h) : Continuous F := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨p, n, hp, rfl⟩
  have hq := hp.eval₂ C g (fun r => isHomogeneous_C α r) hg
  convert PS.isOpen_setOf_eval_ne_zero hq using 1
  ext x
  obtain ⟨h, hx⟩ := hF x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hx, ProjGroup.eval_rep_mk_ne_zero_iff hp, ProjGroup.eval_eval₂_C]

variable {σ : Type}

theorem continuous_pt_right (v : PS (Fin 2)) : Continuous (pt (σ := σ) v) :=
  continuous_of_linear (fun k => C (v.rep k.1) * X k.2)
    (fun k => (isHomogeneous_X ℂ k.2).C_mul _) _ fun x => by
      refine ⟨?_, mk_congr ?_ _ _⟩
      · exact tens_ne_zero (PS.rep_ne_zero v) (PS.rep_ne_zero x)
      · funext k
        simp [tens]

theorem continuous_pt_left (x : PS σ) : Continuous fun v : PS (Fin 2) => pt v x :=
  continuous_of_linear (fun k => C (x.rep k.2) * X k.1)
    (fun k => (isHomogeneous_X ℂ k.1).C_mul _) _ fun v => by
      refine ⟨?_, mk_congr ?_ _ _⟩
      · exact tens_ne_zero (PS.rep_ne_zero v) (PS.rep_ne_zero x)
      · funext k
        simp [tens, mul_comm]

/-! ### The binary forms -/

theorem eval_aeval_poly {α : Type} (g : α → Polynomial ℂ) (p : MvPolynomial α ℂ) (z : ℂ) :
    (aeval g p).eval z = eval (fun i => (g i).eval z) p := by
  rw [aeval_def]
  show Polynomial.evalRingHom z (eval₂ (algebraMap ℂ (Polynomial ℂ)) g p) = _
  rw [eval₂_comp_left]
  congr 1
  ext r
  simp

/-- A binary form vanishing at infinitely many points `(1, z)` vanishes. -/
theorem eval_eq_zero_of_infinite {p : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : {z : ℂ | eval ![1, z] p = 0}.Infinite) (v : Fin 2 → ℂ) : eval v p = 0 := by
  have h1 : aeval (![Polynomial.C 1, Polynomial.X] : Fin 2 → Polynomial ℂ) p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (h.mono fun z hz => ?_)
    simp only [Polynomial.IsRoot, eval_aeval_poly]
    convert hz using 2
    funext i
    fin_cases i <;> simp
  have hfin : ∀ z : ℂ, eval ![1, z] p = 0 := by
    intro z
    have := congrArg (Polynomial.eval z) h1
    rw [eval_aeval_poly, Polynomial.eval_zero] at this
    convert this using 2
    funext i
    fin_cases i <;> simp
  have hv : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → eval v p = 0 := by
    intro v hv0
    have : v = v 0 • ![1, v 1 / v 0] := by
      funext i
      fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ hv0]
    rw [this, eval_smul_of_isHomogeneous hp, hfin, mul_zero]
  by_cases hv0 : v 0 = 0
  · have h2 : aeval (![Polynomial.X, Polynomial.C 1] : Fin 2 → Polynomial ℂ) p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      simp only [Polynomial.IsRoot, eval_aeval_poly]
      refine hv _ ?_
      simpa using ht
    have := congrArg (Polynomial.eval 0) h2
    rw [eval_aeval_poly, Polynomial.eval_zero] at this
    have hv' : v = v 1 • fun i => ((![Polynomial.X, Polynomial.C 1] : Fin 2 → Polynomial ℂ) i).eval 0 := by
      funext i
      fin_cases i <;> simp [hv0]
    rw [hv', eval_smul_of_isHomogeneous hp, this, mul_zero]
  · exact hv v hv0

/-- A closed subset of `ℙ¹` containing infinitely many finite points is everything. -/
theorem eq_univ_of_infinite {Z : Set (PS (Fin 2))} (hZ : IsClosed Z)
    (h : {z : ℂ | fin z ∈ Z}.Infinite) : Z = Set.univ := by
  obtain ⟨S, hS, rfl⟩ := PS.isClosed_iff.mp hZ
  refine Set.eq_univ_of_forall fun v p hpS => ?_
  obtain ⟨n, hn⟩ := hS p hpS
  refine eval_eq_zero_of_infinite hn (h.mono fun z hz => ?_) _
  exact (PS.eval_mk_rep_eq_zero_iff hn _).mp (hz p hpS)

theorem isIrreducible_univ : IsIrreducible (Set.univ : Set (PS (Fin 2))) := by
  refine ⟨⟨infty, trivial⟩, isPreirreducible_iff_closed_union_closed.mpr ?_⟩
  intro Z₁ Z₂ h₁ h₂ h
  by_contra hcon
  push Not at hcon
  have hfin : ∀ {Z : Set (PS (Fin 2))}, IsClosed Z → ¬Set.univ ⊆ Z →
      {z : ℂ | fin z ∈ Z}.Finite := fun hZ hne => by
    by_contra hinf
    exact hne (eq_univ_of_infinite hZ hinf).symm.subset
  have : (Set.univ : Set ℂ) ⊆ {z | fin z ∈ Z₁} ∪ {z | fin z ∈ Z₂} :=
    fun z _ => h (Set.mem_univ (fin z))
  exact Set.infinite_univ ((Set.Finite.union (hfin h₁ hcon.1) (hfin h₂ hcon.2)).subset this)

end

end Masser.Rig
