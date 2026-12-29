import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ACZ

/-- Elementary power margin for the rank-deficit argument. -/
theorem four_pow_ge_eight_mul {k : ℕ} (hk : 2 ≤ k) : 8 * k ≤ 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2 ≤ k
    · have hprev := ih h
      rw [pow_succ]
      omega
    · have he : k = 1 := by omega
      subst k
      decide

/-- The numerical part of the strict rank-deficit >= 2 estimate.
    Parameters P,Q,L can be instantiated by binomial peaks; this lemma
    only consumes their rational squared estimates. -/
theorem large_deficit_arithmetic {k l R S : ℕ}
    (hk : 2 ≤ k) (hl : 0 < l) (hR : 0 < R) (hS : 0 < S)
    (hRS : (l : ℚ) ≤ (k : ℚ) * (R : ℚ) * (S : ℚ))
    (u v P Q L : ℚ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (huP : u ≤ 2 * P) (hvQ : v ≤ 2 * Q)
    (hPupper : (3 * (R : ℚ) + 1) * P ^ 2 ≤ 1)
    (hQupper : (3 * (S : ℚ) + 1) * Q ^ 2 ≤ 1)
    (hLlower : 1 ≤ 4 * (l : ℚ) * L ^ 2) :
    u * v < (2 : ℚ) ^ k * L := by
  have hp : 3 * (R : ℚ) * P ^ 2 ≤ 1 := by nlinarith [sq_nonneg P]
  have hq : 3 * (S : ℚ) * Q ^ 2 ≤ 1 := by nlinarith [sq_nonneg Q]
  have hprod : 9 * (R : ℚ) * (S : ℚ) * (P * Q) ^ 2 ≤ 1 := by
    have hh := mul_le_mul hp hq (by positivity : 0 ≤ 3 * (S : ℚ) * Q ^ 2)
      (by norm_num : (0 : ℚ) ≤ 1)
    nlinarith only [hh]
  have huv := mul_le_mul huP hvQ hv (by positivity : 0 ≤ 2 * P)
  have hsq : (u * v) ^ 2 ≤ 16 * (P * Q) ^ 2 := by
    have hh := mul_le_mul huv huv (mul_nonneg hu hv)
      (by positivity : 0 ≤ (2 * P) * (2 * Q))
    nlinarith only [hh]
  have hgap : 9 * (l : ℚ) * (u * v) ^ 2 ≤ 16 * (k : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right hRS (by positivity : 0 ≤ 9 * (u * v) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 * (R : ℚ) * (S : ℚ))
    have h3 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℚ) ≤ 16)
    have h4 : 9 * (R : ℚ) * (S : ℚ) * (u * v) ^ 2 ≤ 16 := by
      nlinarith only [h2, h3]
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (k : ℚ))
    nlinarith only [h1, h5]
  have h8 : 8 * (k : ℚ) ≤ (4 : ℚ) ^ k := by
    exact_mod_cast four_pow_ge_eight_mul hk
  have hpw : ((2 : ℚ) ^ k) ^ 2 = (4 : ℚ) ^ k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have hscale := mul_le_mul_of_nonneg_left hLlower
    (by positivity : 0 ≤ (9 / 4 : ℚ) * (4 : ℚ) ^ k)
  have hbig : 16 * (k : ℚ) < 9 * (l : ℚ) * ((2 : ℚ) ^ k * L) ^ 2 := by
    have h8' := mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℚ) ≤ (9 / 4 : ℚ))
    rw [mul_pow, hpw]
    have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    nlinarith only [hscale, h8', hk']
  by_contra hn
  have hle : (2 : ℚ) ^ k * L ≤ u * v := le_of_not_gt hn
  have hs := mul_le_mul hle hle (by positivity : 0 ≤ (2 : ℚ) ^ k * L)
    (mul_nonneg hu hv)
  have hs' : ((2 : ℚ) ^ k * L) ^ 2 ≤ (u * v) ^ 2 := by
    simpa only [pow_two] using hs
  have hsc := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 9 * (l : ℚ))
  exact (not_lt_of_ge (le_trans hsc hgap)) hbig

end ACZ

#print axioms ACZ.large_deficit_arithmetic
