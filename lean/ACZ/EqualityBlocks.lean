import ACZ.FullCubeBlocks
import ACZ.Pivots
import ACZ.Binomial
import Mathlib.Tactic.FieldSimp

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

theorem FullCubeModel.card_of_model (M : FullCubeModel A) : A.card = 2 ^ M.d := by
  have hi : Function.Injective (modeledSet M.kind) := by
    intro s t he
    ext i
    have hh := Finset.ext_iff.mp he (M.pivot i)
    simp only [modeledSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rw [M.pivot_kind i] at hh
    simpa [kindVal] using hh
  have hc := congrArg Finset.card M.members
  unfold modeledFamily at hc
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin] at hc
  exact hc

theorem FullCubeModel.card_parts (M : FullCubeModel A) :
    M.d + M.selector.card + M.rest.card = Fintype.card α := by
  have hs : M.pivotSet ⊆ Finset.univ \ M.selector := by
    intro t ht
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, 
      (Finset.disjoint_left.mp M.pivotSet_disjoint_selector) ht⟩
  have h := card_three_parts M.selector M.pivotSet hs
  have hp : M.pivotSet.card = M.d := by simp [FullCubeModel.pivotSet]
  have hr : (Finset.univ \ M.selector) \ M.pivotSet = M.rest := by
    ext t
    simp [FullCubeModel.rest, not_or, and_assoc, and_left_comm]
  rw [hp, hr] at h
  omega

theorem FullCubeModel.card_pairs (M : FullCubeModel A) (l : ℕ) :
    (M.selectorPairs l).card = M.selector.card.choose l * 2 ^ M.rest.card := by
  change ((M.selector.powersetCard l) ×ˢ M.rest.powerset).card = _
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powerset]

/-- A positive-rank binomial atom can attain its peak only on the two
    adjacent maximizing dimensions. -/
theorem binomProb_eq_p_dimension {m t : ℕ} (ht : 0 < t)
    (h : binomProb m t = p t) : m = 2*t-1 ∨ m = 2*t := by
  have htm : t ≤ m := by
    by_contra! hn
    unfold binomProb at h
    rw [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, zero_div] at h
    exact (p_pos t).ne' h.symm
  have hlow : 2*t-1 ≤ m := by
    by_contra! hn
    have hstep := binomProb_step htm
    have hnext := binomProb_le_p (m+1) t
    rw [h] at hstep
    have htc : (t : ℚ) ≤ m := by exact_mod_cast htm
    have hm : (m : ℚ) + 1 < 2*(t:ℚ) := by
      exact_mod_cast (show m+1 < 2*t by omega)
    have hnon : 0 ≤ 2*((m:ℚ)+1-(t:ℚ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hnext hnon
    rw [hstep] at hmul
    have hbad := mul_pos (show 0 < ((m:ℚ)+1)-2*((m:ℚ)+1-(t:ℚ)) by linarith)
      (p_pos t)
    nlinarith only [hmul,hbad]
  have hhigh : m ≤ 2*t := by
    by_contra! hn
    have htm' : t ≤ m-1 := by omega
    have hstep := binomProb_step htm'
    have hp := binomProb_le_p (m-1) t
    rw [show m-1+1=m by omega, h] at hstep
    have hmul := mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ ((m-1:ℕ):ℚ)+1)
    rw [← hstep] at hmul
    have hm : 2*(t:ℚ) < m := by exact_mod_cast hn
    have hbad := mul_pos
      (show 0 < 2*(((m-1:ℕ):ℚ)+1-(t:ℚ))-(((m-1:ℕ):ℚ)+1) by
        rw [Nat.cast_sub (by omega : 1≤m)]
        norm_num
        linarith)
      (p_pos t)
    nlinarith only [hmul,hbad]
  omega

theorem FullCubeModel.equality_selector {l : ℕ} (hl : 0 < l)
    (M : FullCubeModel A) (h : ExactCross l A B)
    (heq : A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α) :
    (M.selector.card = 2*l-1 ∨ M.selector.card = 2*l) ∧
      B.card = (M.selectorPairs l).card := by
  have hB : B.card ≤ M.selector.card.choose l * 2^M.rest.card := by
    simpa only [M.card_pairs] using M.card_le_pairs h
  have hpow : (2:ℚ)^M.d * 2^(M.selector.card + M.rest.card) = 2^Fintype.card α := by
    rw [← pow_add, show M.d + (M.selector.card + M.rest.card) = Fintype.card α by
      have hh := M.card_parts
      omega]
  have heqQ : (A.card : ℚ) * B.card * (4:ℚ)^l =
      (Nat.choose (2*l) l:ℚ) * (2:ℚ)^Fintype.card α := by exact_mod_cast heq
  have hAc : (A.card:ℚ) = 2^M.d := by exact_mod_cast M.card_of_model
  rw [hAc, ← hpow] at heqQ
  have hbprob : (B.card:ℚ) / (2:ℚ)^(M.selector.card + M.rest.card) = p l := by
    unfold p
    have he : (2:ℚ)^M.d ≠ 0 := by positivity
    field_simp
    apply mul_left_cancel₀ he
    nlinarith only [heqQ]
  have hc : (B.card:ℚ) / (2:ℚ)^(M.selector.card + M.rest.card) ≤
      binomProb M.selector.card l := by
    unfold binomProb
    have hBq : (B.card:ℚ) ≤ (M.selector.card.choose l:ℚ)*2^M.rest.card := by
      exact_mod_cast hB
    calc
      _ ≤ ((M.selector.card.choose l:ℚ)*2^M.rest.card) /
          (2:ℚ)^(M.selector.card+M.rest.card) :=
        div_le_div_of_nonneg_right hBq (by positivity)
      _ = _ := by
        rw [pow_add]
        field_simp
  have hbp : binomProb M.selector.card l = p l := by
    rw [hbprob] at hc
    exact le_antisymm (binomProb_le_p _ _) hc
  refine ⟨binomProb_eq_p_dimension hl hbp, ?_⟩
  rw [M.card_pairs]
  have hcard : (B.card:ℚ) / (2:ℚ)^(M.selector.card+M.rest.card) =
      binomProb M.selector.card l := hbprob.trans hbp.symm
  unfold binomProb at hcard
  rw [pow_add] at hcard
  have he : (2:ℚ)^M.selector.card ≠ 0 := by positivity
  field_simp at hcard
  have hq : (B.card:ℚ) = (M.selector.card.choose l:ℚ)*2^M.rest.card := by
    simpa [mul_comm] using hcard
  exact_mod_cast hq

end
end ACZ

#print axioms ACZ.binomProb_eq_p_dimension
#print axioms ACZ.FullCubeModel.equality_selector
