import masser.Scaffold.S6.Bezout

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
* `finite_fst_of_inter_eq_bot` (rigidity): an algebraic subgroup of `𝔾_a × E` meeting
  `𝔾_a × 0` trivially has finite projection to `ℂ`. `eq_prod_of_infinite_fst` follows from
  it by elementary arguments (proved in `wt/wip/proofs/S7/Subgroups.lean`).
* `dim_gaProd_prod` and `card_le_deg_gaProd_prod`: `ℂ × B` has dimension `1` and degree
  at least `#B` (its components are the lines `ℂ × {b}`; from S6b `card_le_deg`).

These replace Masser's Lemmas 2 and 4 in the proof of S7c: with Philippon's zero
estimate (S7b) for `Σ = {s (1, P) : s ≤ S₁}` no stabilizer construction is needed.
-/

namespace Masser.ProjGroup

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

theorem gaProdι_injective : Function.Injective E.gaProdι := by
  sorry

theorem gaProdι_isLocallyClosed : IsLocallyClosed (Set.range E.gaProdι) := by
  sorry

theorem gaProdι_isIrreducible : IsIrreducible (Set.range E.gaProdι) := by
  sorry

theorem gaProdι_addLaw :
    IsLocalLaw (fun _ => True) E.gaProdι E.gaProdι fun x y => E.gaProdι (x + y) := by
  sorry

theorem gaProdι_negLaw : ∃ d, IsLocalMap (fun _ => True) d E.gaProdι E.gaProdι fun x => -x := by
  sorry

/-- `𝔾_a × E` as an embedded group variety (Segre embedding). -/
noncomputable def gaProd : ProjGroup (Fin 2 × σ) where
  G := ℂ × E.G
  ι := E.gaProdι
  injective := E.gaProdι_injective
  isLocallyClosed := E.gaProdι_isLocallyClosed
  isIrreducible := E.gaProdι_isIrreducible
  addLaw := E.gaProdι_addLaw
  negLaw := E.gaProdι_negLaw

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
  sorry

theorem dim_gaProd_prod (B : AddSubgroup E.G) (hB : (B : Set E.G).Finite) :
    PS.dim (E.gaProdι '' ((⊤ : AddSubgroup ℂ).prod B : Set (ℂ × E.G))) = 1 := by
  sorry

theorem card_le_deg_gaProd_prod (B : AddSubgroup E.G) (hB : (B : Set E.G).Finite) :
    ((B : Set E.G).ncard : ℝ) ≤
      PS.deg (E.gaProdι '' ((⊤ : AddSubgroup ℂ).prod B : Set (ℂ × E.G))) := by
  sorry

end Masser.ProjGroup