import masser.Scaffold.S6.Bezout

/-!
# S7a. Algebraic subgroups of embedded group varieties

* `exists_algSubgroup_between` (Masser 1984, Lemma 2 = Masser–Wüstholz, Invent. Math. 72
  (1983), Ch. I, Proposition): an algebraic subgroup `H` inside an algebraic subset `S`
  defined in degree `≤ D` lies in an algebraic subgroup `H' ⊆ S` defined in degree `≤ c D`
  (take `H'` = the stabilizer-type set `⋂_{s} (S - s)` over a finite subset, written with
  the addition laws of bidegree `(a, b)`; `c` depends on `a, b`).
* `finite_algSubgroups_of_bounded_degree`: an algebraic subgroup defined in degree `≤ D`
  has at most `c D^(dim)` connected components (from S6b).

TODO (needs the definition of the product `𝔾_a × E` as a `ProjGroup` via the Segre
embedding `ℙ¹ × ℙ^σ ↪ ℙ^(Fin 2 × σ)`, i.e. a real definition `ProjGroup.gaProd` with its
addition law; designable once S0's `IsLocalLaw` API has products):
* Masser 1984, Lemma 4: for `E` simple, a proper algebraic subgroup `H` of `𝔾_a × E`
  defined in degree `≤ D` with `π_ℂ(H) ≠ 0` has `π_E(H)` finite of order `≤ c D^g`
  (Kolchin's theorem on algebraic subgroups of products, Amer. J. Math. 90 (1968), and
  S6b for the count of components of `ℙ¹ × B`).
-/

namespace Masser.ProjGroup

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

theorem exists_algSubgroup_between :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ D : ℕ, 1 ≤ D → ∀ S : Set E.G, E.DefinedIn D S →
      ∀ H : AddSubgroup E.G, E.IsAlgSubgroup H → (H : Set E.G) ⊆ S →
        ∃ H' : AddSubgroup E.G, E.IsAlgSubgroup H' ∧ E.DefinedIn (c * D) H' ∧ H ≤ H' ∧
          (H' : Set E.G) ⊆ S := by
  sorry

end Masser.ProjGroup
