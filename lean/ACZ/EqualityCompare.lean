import ACZ.UpperCompare

namespace ACZ

/-- Non-strict product comparison for the equality analysis:
    the affine density threshold is still strict. -/
theorem force_density_of_ge_product {l : ℕ} (hl : 0 < l)
    (r s u v : ℚ) (hsum : r * s = (l : ℚ))
    (hr : 1 < |r|) (hs : 1 < |s|) (hu : 0 ≤ u)
    (hvBound : v ≤ 2 * p (Nat.ceil |s|))
    (hprod : 2 * p l ≤ u * v) :
    1 < |r| * u ^ 2 := by
  let S := Nat.ceil |s|
  have hsp : 0 < |s| := lt_trans zero_lt_one hs
  have habs : |r| * |s| = (l : ℚ) := by
    rw [← abs_mul, hsum, abs_of_nonneg (by positivity : 0 ≤ (l : ℚ))]
  have hsl : |s| < (l : ℚ) := by
    rw [← habs]
    simpa using mul_lt_mul_of_pos_right hr hsp
  have hSle : S ≤ l := Nat.ceil_le.mpr (le_of_lt hsl)
  have hps : 0 < p S := p_pos _
  have hle : p l ≤ u * p S := by
    have hh := mul_le_mul_of_nonneg_left hvBound hu
    change u * v ≤ u * (2 * p S) at hh
    linarith
  by_cases hSlt : S < l
  · have hsq : p l ^ 2 ≤ (u * p S) ^ 2 := by
      have hm := mul_le_mul hle hle (p_nonneg l) (le_trans (p_nonneg l) hle)
      simpa only [pow_two] using hm
    have hmono := p_sq_strictMono hSlt
    have hsceil : |s| ≤ (S : ℚ) := Nat.le_ceil _
    have h1 := mul_le_mul_of_nonneg_right hsceil (sq_nonneg (p S))
    have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (l : ℚ))
    have h3 : |s| * p S ^ 2 < ((l : ℚ) * u ^ 2) * p S ^ 2 := by
      nlinarith only [hmono, h1, h2]
    by_contra hn
    have hn' : |r| * u ^ 2 ≤ 1 := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_right hn' (abs_nonneg s)
    have h4 : (l : ℚ) * u ^ 2 ≤ |s| := by
      rw [← habs]
      nlinarith only [hm]
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (p S))
    exact (not_lt_of_ge h5) h3
  · have hSeq : S = l := by omega
    have hu1 : 1 ≤ u := by
      by_contra hh
      have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hh) (p_pos l)
      rw [one_mul] at hlt
      rw [hSeq] at hle
      exact (not_lt_of_ge hle) hlt
    have hu2 : 1 ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    have hh := mul_le_mul_of_nonneg_left hu2 (abs_nonneg r)
    rw [mul_one] at hh
    exact lt_of_lt_of_le hr hh

end ACZ

#print axioms ACZ.force_density_of_ge_product
