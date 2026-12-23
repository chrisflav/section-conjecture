import masser.Scaffold.S0.Embedded

/-!
# S8b. Restriction of an embedded group to a closed irreducible subgroup

A subgroup `B` of `E.G` whose image is closed and irreducible is again a `ProjGroup` in the
same projective space, with the same addition and negation laws.
-/

namespace Masser

variable {σ : Type} [Fintype σ]

namespace ProjGroup

/-- The restriction of `E` to a subgroup with closed irreducible image. -/
def restrict (E : ProjGroup σ) (B : AddSubgroup E.G) (hc : IsClosed (E.ι '' B))
    (hi : IsIrreducible (E.ι '' B)) : ProjGroup σ where
  G := B
  ι := E.ι ∘ Subtype.val
  injective := E.injective.comp Subtype.val_injective
  isLocallyClosed := by
    rw [Set.range_comp, Subtype.range_coe]
    exact hc.isLocallyClosed
  isIrreducible := by
    rw [Set.range_comp, Subtype.range_coe]
    exact hi
  addLaw := by
    obtain ⟨J, hJ, a, b, F, hP, hh, hne, hrep⟩ := E.addLaw
    exact ⟨J, hJ, a, b, F, hP, hh, fun x y => hne x y, fun x y j h => hrep x y j h⟩
  negLaw := by
    obtain ⟨d, J, hJ, F, hP, hh, hne, hrep⟩ := E.negLaw
    exact ⟨d, J, hJ, F, hP, hh, fun x => hne x, fun x j h => hrep x j h⟩

variable (E : ProjGroup σ) (B : AddSubgroup E.G) (hc : IsClosed (E.ι '' B))
  (hi : IsIrreducible (E.ι '' B))

@[simp]
theorem restrict_ι (x : B) : (E.restrict B hc hi).ι x = E.ι x := rfl

theorem range_restrict_ι : Set.range (E.restrict B hc hi).ι = E.ι '' B := by
  change Set.range (E.ι ∘ Subtype.val) = _
  rw [Set.range_comp, Subtype.range_coe]

theorem restrict_isAbelian : (E.restrict B hc hi).IsAbelian := by
  rw [IsAbelian, range_restrict_ι]
  exact hc

end ProjGroup

end Masser
