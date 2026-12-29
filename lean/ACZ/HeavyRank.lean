import ACZ.WeightedLevel

open scoped BigOperators

namespace ACZ
namespace WeightFibers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Heavy-bit cap: a selected bit weighs at most 1/2 unless it is heavy,
    and at most 1 even when it is heavy. This is an actual sum bound. -/
theorem weightSum_heavyRank {w : α→ℚ} (hw : ∀ i,w i≤1) (s : Finset α) :
    2*weightSum w s ≤ (s.card:ℚ)+
      ((Finset.univ.filter (fun i:α=>1/2<w i)).card:ℚ) := by
  classical
  have hs : ∀ i∈s, 2*w i≤1+(if 1/2<w i then (1:ℚ) else 0) := by
    intro i hi
    by_cases h : 1/2<w i
    · rw [if_pos h]
      linarith [hw i]
    · rw [if_neg h]
      linarith [le_of_not_gt h]
  calc
    2*weightSum w s = ∑ i ∈ s, 2*w i := by unfold weightSum; rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (1+(if 1/2<w i then (1:ℚ) else 0)) := Finset.sum_le_sum hs
    _ = (s.card:ℚ)+((s.filter (fun i=>1/2<w i)).card:ℚ) := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have h : ((s.filter (fun i=>1/2<w i)).card:ℚ) ≤
          ((Finset.univ.filter (fun i:α=>1/2<w i)).card:ℚ) := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter
          (fun i=>1/2<w i) (Finset.subset_univ s)))
      linarith

theorem weightedHeavyRank_density_le {w : α→ℚ} {H : ℚ}
    (hwpos : ∀ i,0<w i) (hwle : ∀ i,w i≤1) :
    density (weightedLevel w H) ≤
      p (Nat.ceil (2*H-((Finset.univ.filter (fun i:α=>1/2<w i)).card:ℚ))) := by
  apply antichain_density_le_p _ (weighted_level_antichain hwpos)
  intro s hs
  apply Nat.ceil_le.mpr
  have h := weightSum_heavyRank hwle s
  rw [mem_weightedLevel.mp hs] at h
  linarith

theorem weightedHeavyRank_density_le_of_lt {w : α→ℚ} {H : ℚ} {R : ℕ}
    (hwpos : ∀ i,0<w i) (hwle : ∀ i,w i≤1)
    (hr : (R:ℚ)-1 < 2*H-((Finset.univ.filter (fun i:α=>1/2<w i)).card:ℚ)) :
    density (weightedLevel w H) ≤ p R := by
  apply antichain_density_le_p _ (weighted_level_antichain hwpos)
  intro s hs
  have h := weightSum_heavyRank hwle s
  rw [mem_weightedLevel.mp hs] at h
  by_contra! hn
  have hc : (s.card:ℚ)+1≤(R:ℚ) := by
    exact_mod_cast (show s.card+1≤R by omega)
  linarith

end WeightFibers
end ACZ

#print axioms ACZ.WeightFibers.weightSum_heavyRank
#print axioms ACZ.WeightFibers.weightedHeavyRank_density_le
#print axioms ACZ.WeightFibers.weightedHeavyRank_density_le_of_lt


