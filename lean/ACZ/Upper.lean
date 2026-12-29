import ACZ.UpperCompare
import ACZ.Rigidity

namespace ACZ

open scoped BigOperators

/-- The rank-one remainder argument: large intercepts on both sides
    force a contradiction using affine rigidity and the exact mixed
    coefficient identities of the actual pivot representation. -/
theorem PivotCertificate.rank_one_bound {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) {A B : Finset (Finset α)}
    (C : PivotCertificate l A B) (hEA : C.EA.Nonempty) (hEB : C.EB.Nonempty)
    (hk : C.K.card = 1) :
    density C.EA * density C.EB ≤ 2 * p l := by
  classical
  obtain ⟨t, hK⟩ := Finset.card_eq_one.mp hk
  have ht : t ∈ C.K := by simp [hK]
  obtain ⟨hc, hf, hg, hmix⟩ := C.singleton_coefficients t hK
  have haB : density C.EA ≤ 2 * p (Nat.ceil |C.r t|) :=
    Rigidity.affine_intercept_bound C.EA (C.r t) (C.a t) (C.boundA t ht)
      (C.binaryA t)
  have hbB : density C.EB ≤ 2 * p (Nat.ceil |C.s t|) :=
    Rigidity.affine_intercept_bound C.EB (C.s t) (C.b t) (C.boundB t ht)
      (C.binaryB t)
  by_cases hsmallA : |C.r t| ≤ 1
  · exact small_intercept_comparison (C.r t) (C.s t)
      (density C.EA) (density C.EB) hc hsmallA
      (density_le_one_actual _) (density_nonneg _) hbB
  by_cases hsmallB : |C.s t| ≤ 1
  · rw [mul_comm]
    exact small_intercept_comparison (C.s t) (C.r t)
      (density C.EB) (density C.EA) (by simpa [mul_comm] using hc) hsmallB
      (density_le_one_actual _) (density_nonneg _) haB
  have hr : 1 < |C.r t| := lt_of_not_ge hsmallA
  have hs : 1 < |C.s t| := lt_of_not_ge hsmallB
  by_contra hbad
  have hprod : 2 * p l < density C.EA * density C.EB := lt_of_not_ge hbad
  have hρA : 1 < |C.r t| * density C.EA ^ 2 :=
    force_density_of_large_product hl (C.r t) (C.s t) (density C.EA)
      (density C.EB) hc hr hs (density_nonneg _) hbB hprod
  have hρB : 1 < |C.s t| * density C.EB ^ 2 :=
    force_density_of_large_product hl (C.s t) (C.r t) (density C.EB)
      (density C.EA) (by simpa [mul_comm] using hc) hs hr
      (density_nonneg _) haB (by simpa [mul_comm] using hprod)
  have hspanA : Rigidity.AffineSpans C.EA := by
    intro c w hzero
    obtain ⟨hc', hw⟩ := C.spanA c w hzero
    exact ⟨hc', funext hw⟩
  have hspanB : Rigidity.AffineSpans C.EB := by
    intro c w hzero
    obtain ⟨hc', hw⟩ := C.spanB c w hzero
    exact ⟨hc', funext hw⟩
  have haunit := Rigidity.affine_coefficients_unit C.EA (C.r t) (C.a t)
    (C.boundA t ht) hr hρA (C.binaryA t)
  have hbunit := Rigidity.affine_coefficients_unit C.EB (C.s t) (C.b t)
    (C.boundB t ht) hs hρB (C.binaryB t)
  have hanon : ∃ i, C.a t i ≠ 0 := by
    by_contra hh
    push_neg at hh
    obtain ⟨x, hx⟩ := hEA
    have hb := C.binaryA t x hx
    simp [hh] at hb
    rcases hb with hzero | hone
    · norm_num [hzero] at hr
    · simp [hone] at hr
  have hbnon : ∃ j, C.b t j ≠ 0 := by
    by_contra hh
    push_neg at hh
    obtain ⟨y, hy⟩ := hEB
    have hb := C.binaryB t y hy
    simp [hh] at hb
    rcases hb with hzero | hone
    · norm_num [hzero] at hs
    · simp [hone] at hs
  obtain ⟨i, hi⟩ := hanon
  obtain ⟨j, hj⟩ := hbnon
  have hfval : C.f0 j = C.r t ∨ C.f0 j = - C.r t := by
    rcases hbunit j with hzero | hone | hneg
    · exact (hj hzero).elim
    · right
      rw [hf j, hone, mul_one]
    · left
      rw [hf j, hneg]
      ring
  have hgval : C.g0 i = C.s t ∨ C.g0 i = - C.s t := by
    rcases haunit i with hzero | hone | hneg
    · exact (hi hzero).elim
    · right
      rw [hg i, hone, mul_one]
    · left
      rw [hg i, hneg]
      ring
  obtain ⟨hf0, hfc⟩ := Rigidity.rigid_intercept C.EA (C.r t) (C.a t)
    (C.boundA t ht) hr hρA (C.binaryA t) hspanA
    (C.f0 j) (C.f j) (C.binaryF j) hfval
  obtain ⟨hg0, hgc⟩ := Rigidity.rigid_intercept C.EB (C.s t) (C.b t)
    (C.boundB t ht) hs hρB (C.binaryB t) hspanB
    (C.g0 i) (C.g i) (C.binaryG i) hgval
  have hrne : C.r t ≠ 0 := by
    intro hzero
    norm_num [hzero] at hr
  have hsne : C.s t ≠ 0 := by
    intro hzero
    norm_num [hzero] at hs
  have hβ : C.b t j = -1 := by
    have hmul : C.r t * (C.b t j + 1) = 0 := by nlinarith only [hf j, hf0]
    have hh := (mul_eq_zero.mp hmul).resolve_left hrne
    linarith
  have hα : C.a t i = -1 := by
    have hmul : C.s t * (C.a t i + 1) = 0 := by nlinarith only [hg i, hg0]
    have hh := (mul_eq_zero.mp hmul).resolve_left hsne
    linarith
  have hm := hmix i j
  rw [hfc, hgc, hα, hβ] at hm
  norm_num at hm

theorem PivotCertificate.density_upper {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) {A B : Finset (Finset α)}
    (C : PivotCertificate l A B) (hEA : C.EA.Nonempty) (hEB : C.EB.Nonempty) :
    density C.EA * density C.EB ≤ (2 : ℚ) ^ C.K.card * p l := by
  by_cases hk : 2 ≤ C.K.card
  · exact le_of_lt (C.deficit_bound_of_intercept hl hk
      (fun t ht => Rigidity.affine_intercept_bound C.EA (C.r t) (C.a t)
        (C.boundA t ht) (C.binaryA t))
      (fun t ht => Rigidity.affine_intercept_bound C.EB (C.s t) (C.b t)
        (C.boundB t ht) (C.binaryB t)))
  · have hp := Finset.card_pos.mpr C.nonemptyK
    have hk1 : C.K.card = 1 := by omega
    simpa [hk1] using C.rank_one_bound hl hEA hEB hk1

/-- Universal ACZ product bound on the actual finite families. Scaled to
    natural arithmetic to avoid negative exponents when the ground is small. -/
theorem acz_product {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) (A B : Finset (Finset α)) (h : ExactCross l A B) :
    A.card * B.card * 4 ^ l ≤ Nat.choose (2*l) l * 2 ^ Fintype.card α := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨C⟩ := exists_pivotCertificate hl hA hB h
      have hEA : C.EA.Nonempty := by
        apply Finset.card_pos.mp
        rw [C.cardEA]
        exact Finset.card_pos.mpr hA
      have hEB : C.EB.Nonempty := by
        apply Finset.card_pos.mp
        rw [C.cardEB]
        exact Finset.card_pos.mpr hB
      exact C.scaled_product_of_density (C.density_upper hl hEA hEB)
    · have hb := Finset.not_nonempty_iff_eq_empty.mp hB
      simp [hb]
  · have ha := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [ha]

end ACZ

#print axioms ACZ.PivotCertificate.rank_one_bound
#print axioms ACZ.PivotCertificate.density_upper
#print axioms ACZ.acz_product
