import ACZ.UpperArithmetic
import ACZ.UpperCoefficients
import ACZ.WeightedLevel

namespace ACZ

open scoped BigOperators

theorem density_le_one_actual {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) : density E ≤ 1 := by
  unfold density
  apply (div_le_one (by positivity)).mpr
  have h := Finset.card_le_univ E
  rw [Fintype.card_finset] at h
  exact_mod_cast h

theorem small_intercept_comparison {l : ℕ}
    (r s u v : ℚ) (hsum : r * s = (l : ℚ))
    (hr : |r| ≤ 1) (hu : u ≤ 1) (hv : 0 ≤ v)
    (hvBound : v ≤ 2 * p (Nat.ceil |s|)) :
    u * v ≤ 2 * p l := by
  have habs : |r| * |s| = (l : ℚ) := by
    rw [← abs_mul, hsum, abs_of_nonneg (by positivity : 0 ≤ (l : ℚ))]
  have hsl : (l : ℚ) ≤ |s| := by
    rw [← habs]
    simpa using mul_le_mul_of_nonneg_right hr (abs_nonneg s)
  have hceil : l ≤ Nat.ceil |s| := Nat.cast_le.mp (le_trans hsl (Nat.le_ceil |s|))
  calc
    u * v ≤ 1 * v := mul_le_mul_of_nonneg_right hu hv
    _ = v := one_mul v
    _ ≤ 2 * p (Nat.ceil |s|) := hvBound
    _ ≤ 2 * p l := mul_le_mul_of_nonneg_left (p_antitone hceil) (by norm_num)

theorem force_density_of_large_product {l : ℕ} (hl : 0 < l)
    (r s u v : ℚ) (hsum : r * s = (l : ℚ))
    (hr : 1 < |r|) (hs : 1 < |s|) (hu : 0 ≤ u)
    (hvBound : v ≤ 2 * p (Nat.ceil |s|))
    (hprod : 2 * p l < u * v) :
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
  have hlt : p l < u * p S := by
    have hh := mul_le_mul_of_nonneg_left hvBound hu
    change u * v ≤ u * (2 * p S) at hh
    linarith
  have hsq : p l ^ 2 < (u * p S) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hlt (p_pos l)
    have h2 := mul_lt_mul_of_pos_right hlt (lt_trans (p_pos l) hlt)
    nlinarith only [h1, h2]
  have hmono := p_sq_strictMono.monotone hSle
  have hsceil : |s| ≤ (S : ℚ) := Nat.le_ceil _
  have h1 := mul_le_mul_of_nonneg_right hsceil (sq_nonneg (p S))
  have h2 := mul_lt_mul_of_pos_left hsq (by exact_mod_cast hl : 0 < (l : ℚ))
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

theorem PivotCertificate.deficit_bound_of_intercept {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) {A B : Finset (Finset α)} (C : PivotCertificate l A B)
    (hk : 2 ≤ C.K.card)
    (hA : ∀ t ∈ C.K, density C.EA ≤ 2 * p (Nat.ceil |C.r t|))
    (hB : ∀ t ∈ C.K, density C.EB ≤ 2 * p (Nat.ceil |C.s t|)) :
    density C.EA * density C.EB < (2 : ℚ) ^ C.K.card * p l := by
  obtain ⟨t, ht, hh⟩ := C.exists_large_residual
  let R := Nat.ceil |C.r t|
  let S := Nat.ceil |C.s t|
  have hp : 0 < C.r t * C.s t := by
    by_contra hn
    have hnon : C.r t * C.s t ≤ 0 := le_of_not_gt hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (C.K.card : ℚ)) hnon
    exact (not_le_of_gt (by exact_mod_cast hl : 0 < (l : ℚ))) (hh.trans hz)
  have habs : |C.r t| * |C.s t| = C.r t * C.s t := by
    rw [← abs_mul, abs_of_pos hp]
  have hr : 0 < R :=
    Nat.ceil_pos.mpr (abs_pos.mpr (fun h => by rw [h, zero_mul] at hp; exact (lt_irrefl 0 hp)))
  have hs : 0 < S :=
    Nat.ceil_pos.mpr (abs_pos.mpr (fun h => by rw [h, mul_zero] at hp; exact (lt_irrefl 0 hp)))
  have hRS : (l : ℚ) ≤ (C.K.card : ℚ) * (R : ℚ) * (S : ℚ) := by
    have hR : |C.r t| ≤ (R : ℚ) := Nat.le_ceil _
    have hS : |C.s t| ≤ (S : ℚ) := Nat.le_ceil _
    have hmul := mul_le_mul hR hS (abs_nonneg _) (by positivity : 0 ≤ (R : ℚ))
    rw [habs] at hmul
    have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (C.K.card : ℚ))
    nlinarith only [hh, hmul']
  exact large_deficit_arithmetic hk hl hr hs hRS
    (density C.EA) (density C.EB) (p R) (p S) (p l)
    (density_nonneg _) (density_nonneg _) (p_nonneg _) (p_nonneg _) (p_nonneg _)
    (hA t ht) (hB t ht) (p_sq_upper R) (p_sq_upper S) (p_sq_lower hl)

theorem PivotCertificate.scaled_product_of_density {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (C : PivotCertificate l A B)
    (h : density C.EA * density C.EB ≤ (2 : ℚ) ^ C.K.card * p l) :
    A.card * B.card * 4 ^ l ≤ Nat.choose (2*l) l * 2 ^ Fintype.card α := by
  unfold density p at h
  rw [C.cardEA, C.cardEB, Fintype.card_fin, Fintype.card_fin] at h
  have hnrm : ((A.card : ℚ) * B.card) / ((2 : ℚ)^C.d * 2^C.e) ≤
      ((2 : ℚ)^C.K.card * Nat.choose (2*l) l) / (4 : ℚ)^l := by
    convert h using 1 <;> ring
  have h' := (div_le_div_iff₀ (by positivity : 0 < (2 : ℚ)^C.d * 2^C.e)
    (by positivity : 0 < (4 : ℚ)^l)).mp hnrm
  have hpow : (2 : ℚ) ^ C.d * 2 ^ C.e * 2 ^ C.K.card = 2 ^ Fintype.card α := by
    rw [← pow_add, ← pow_add, C.dimension]
  have ht : (A.card : ℚ) * B.card * (4 : ℚ)^l ≤
      (Nat.choose (2*l) l : ℚ) * (2 : ℚ)^Fintype.card α := by
    calc
      (A.card : ℚ) * B.card * (4 : ℚ)^l ≤
          (2 : ℚ)^C.K.card * Nat.choose (2*l) l * (2^C.d * 2^C.e) := h'
      _ = (Nat.choose (2*l) l : ℚ) * (2 : ℚ)^Fintype.card α := by
        rw [← hpow]
        ring
  exact_mod_cast ht

end ACZ

#print axioms ACZ.small_intercept_comparison
#print axioms ACZ.force_density_of_large_product
#print axioms ACZ.PivotCertificate.deficit_bound_of_intercept
#print axioms ACZ.PivotCertificate.scaled_product_of_density
