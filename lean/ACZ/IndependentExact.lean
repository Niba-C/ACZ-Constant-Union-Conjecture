import ACZ.Upper

/-! Independent theorem signature audit: no nonempty, saturation, irreducibility,
    rank, affine-coordinate, or auxiliary parameter premises. -/

universe u

theorem acz_independent_exact :
    ∀ (α : Type u) [Fintype α] [DecidableEq α]
      (ℓ : ℕ) (hℓ : 1≤ℓ) (A B : Finset (Finset α)),
      (∀ a∈A, ∀ b∈B, (a∩b).card=ℓ) →
      A.card * B.card * 4^ℓ ≤ Nat.choose (2*ℓ) ℓ * 2^Fintype.card α := by
  intro α instF instD ℓ hℓ A B h
  have hx : ACZ.ExactCross ℓ A B := h
  exact ACZ.acz_product (by omega) A B hx

#check acz_independent_exact
#print axioms acz_independent_exact
#check ACZ.acz_product
#print axioms ACZ.acz_product
#print ACZ.ExactCross
#print ACZ.density
#print ACZ.p
#print axioms ACZ.p_step
#print axioms ACZ.p_sq_upper
#print axioms ACZ.p_sq_lower
#print axioms ACZ.p_sq_strictMono
#print axioms ACZ.antichain_density_le_p
#print axioms ACZ.weighted_level_density_le
#print axioms ACZ.WeightFibers.weightedHeavyLight_density_le
#print axioms ACZ.WeightFibers.weightedHeavyRank_density_le_of_lt
#print axioms ACZ.WeightFibers.weightedFractional_density_le
