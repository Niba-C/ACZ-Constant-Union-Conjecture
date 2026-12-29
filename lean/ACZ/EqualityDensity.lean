import ACZ.Upper
import ACZ.EqualityCompare
import ACZ.FullCube
import ACZ.RankWitness
import Mathlib.Tactic.FieldSimp

namespace ACZ

open scoped BigOperators

theorem density_pos_actual {α : Type*} [Fintype α] [DecidableEq α]
    {E : Finset (Finset α)} (hE : E.Nonempty) : 0 < density E := by
  unfold density
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr hE) (by positivity)

/-- Equality in the rank-one proof forces a full projected cube on one side. -/
theorem PivotCertificate.equality_density_full {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) {A B : Finset (Finset α)}
    (C : PivotCertificate l A B) (hEA : C.EA.Nonempty) (hEB : C.EB.Nonempty)
    (hprodEq' : density C.EA * density C.EB = (2:ℚ)^C.K.card * p l) :
    density C.EA = 1 ∨ density C.EB = 1 := by
  classical
  have hA : ∀ t ∈ C.K, density C.EA ≤ 2 * p (Nat.ceil |C.r t|) :=
    fun t ht => Rigidity.affine_intercept_bound C.EA (C.r t) (C.a t)
      (C.boundA t ht) (C.binaryA t)
  have hB : ∀ t ∈ C.K, density C.EB ≤ 2 * p (Nat.ceil |C.s t|) :=
    fun t ht => Rigidity.affine_intercept_bound C.EB (C.s t) (C.b t)
      (C.boundB t ht) (C.binaryB t)
  have hk : C.K.card = 1 := by
    have hp := Finset.card_pos.mpr C.nonemptyK
    by_contra hn
    have hh := C.deficit_bound_of_intercept hl (by omega : 2≤C.K.card) hA hB
    rw [hprodEq'] at hh
    exact (lt_irrefl _ hh)
  have hprodEq : density C.EA * density C.EB = 2 * p l := by
    simpa [hk] using hprodEq'
  obtain ⟨t, hK⟩ := Finset.card_eq_one.mp hk
  have ht : t ∈ C.K := by simp [hK]
  obtain ⟨hc, hf, hg, hmix⟩ := C.singleton_coefficients t hK
  by_cases hsmallA : |C.r t| ≤ 1
  · left
    have habs : |C.r t| * |C.s t| = (l:ℚ) := by
      rw [← abs_mul, hc, abs_of_nonneg (by positivity : 0 ≤ (l:ℚ))]
    have hsl : (l:ℚ) ≤ |C.s t| := by
      rw [← habs]
      simpa using mul_le_mul_of_nonneg_right hsmallA (abs_nonneg (C.s t))
    have hceil : l ≤ Nat.ceil |C.s t| := Nat.cast_le.mp (hsl.trans (Nat.le_ceil _))
    have hB' : density C.EB ≤ 2*p l :=
      (hB t ht).trans (mul_le_mul_of_nonneg_left (p_antitone hceil) (by norm_num))
    by_contra hn
    have hh := mul_lt_mul_of_pos_right
      (lt_of_le_of_ne (density_le_one_actual C.EA) hn) (density_pos_actual hEB)
    rw [one_mul, hprodEq] at hh
    exact (not_lt_of_ge hB') hh
  by_cases hsmallB : |C.s t| ≤ 1
  · right
    have habs : |C.s t| * |C.r t| = (l:ℚ) := by
      rw [mul_comm, ← abs_mul, hc, abs_of_nonneg (by positivity : 0 ≤ (l:ℚ))]
    have hrl : (l:ℚ) ≤ |C.r t| := by
      rw [← habs]
      simpa using mul_le_mul_of_nonneg_right hsmallB (abs_nonneg (C.r t))
    have hceil : l ≤ Nat.ceil |C.r t| := Nat.cast_le.mp (hrl.trans (Nat.le_ceil _))
    have hA' : density C.EA ≤ 2*p l :=
      (hA t ht).trans (mul_le_mul_of_nonneg_left (p_antitone hceil) (by norm_num))
    by_contra hn
    have hh := mul_lt_mul_of_pos_left
      (lt_of_le_of_ne (density_le_one_actual C.EB) hn) (density_pos_actual hEA)
    rw [mul_one, hprodEq] at hh
    exact (not_lt_of_ge hA') hh
  exfalso
  have hr : 1 < |C.r t| := lt_of_not_ge hsmallA
  have hs : 1 < |C.s t| := lt_of_not_ge hsmallB
  have hρA : 1 < |C.r t| * density C.EA ^ 2 :=
    force_density_of_ge_product hl (C.r t) (C.s t) (density C.EA)
      (density C.EB) hc hr hs (density_nonneg _) (hB t ht) hprodEq.symm.le
  have hρB : 1 < |C.s t| * density C.EB ^ 2 :=
    force_density_of_ge_product hl (C.s t) (C.r t) (density C.EB)
      (density C.EA) (by simpa [mul_comm] using hc) hs hr
      (density_nonneg _) (hA t ht) (by simpa [mul_comm] using hprodEq.symm.le)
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

theorem PivotCertificate.density_eq_of_scaled {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (C : PivotCertificate l A B)
    (heq : A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α) :
    density C.EA * density C.EB = (2:ℚ)^C.K.card * p l := by
  have hq : (A.card:ℚ) * B.card * (4:ℚ)^l =
      (Nat.choose (2*l) l:ℚ) * (2:ℚ)^Fintype.card α := by exact_mod_cast heq
  have hp : (2:ℚ)^C.d * 2^C.e * 2^C.K.card = 2^Fintype.card α := by
    rw [← pow_add, ← pow_add, C.dimension]
  unfold density p
  rw [C.cardEA, C.cardEB, Fintype.card_fin, Fintype.card_fin]
  have hnrm : ((A.card:ℚ)*B.card)/((2:ℚ)^C.d*2^C.e) =
      ((2:ℚ)^C.K.card*Nat.choose (2*l) l)/(4:ℚ)^l := by
    field_simp
    rw [← hp] at hq
    nlinarith only [hq]
  convert hnrm using 1 <;> ring

theorem card_eq_pow_of_density_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Finset (Finset ι)} (h : density E = 1) :
    E.card = 2^Fintype.card ι := by
  unfold density at h
  have hh := (div_eq_iff (by positivity : (2:ℚ)^Fintype.card ι ≠ 0)).mp h
  rw [one_mul] at hh
  exact_mod_cast hh

/-- For an equality pair, one of the actual families admits a full cube
    model. This is separate from the frozen universal upper theorem. -/
theorem acz_equality_fullCube {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) {A B : Finset (Finset α)}
    (h : ExactCross l A B)
    (heq : A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α) :
    Nonempty (FullCubeModel A) ∨ Nonempty (FullCubeModel B) := by
  classical
  have hp : 0 < Nat.choose (2*l) l * 2^Fintype.card α :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hA : A.Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have hzero : A.card * B.card * 4^l = 0 := by rw [hz]; simp
    exact (Nat.ne_of_gt hp) (heq.symm.trans hzero)
  have hB : B.Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have hzero : A.card * B.card * 4^l = 0 := by rw [hz]; simp
    exact (Nat.ne_of_gt hp) (heq.symm.trans hzero)
  obtain ⟨a₀,ha₀,b₀,hb₀,C,hd,he⟩ := exists_pivotCertificate_rankWitness hl hA hB h
  have hEA : C.EA.Nonempty := by
    apply Finset.card_pos.mp
    rw [C.cardEA]
    exact Finset.card_pos.mpr hA
  have hEB : C.EB.Nonempty := by
    apply Finset.card_pos.mp
    rw [C.cardEB]
    exact Finset.card_pos.mpr hB
  have hD := C.density_eq_of_scaled heq
  rcases C.equality_density_full hl hEA hEB hD with hA1 | hB1
  · left
    apply fullCube_model_of_card a₀
    have hh := card_eq_pow_of_density_eq_one hA1
    rw [C.cardEA, Fintype.card_fin, hd] at hh
    exact hh
  · right
    apply fullCube_model_of_card b₀
    have hh := card_eq_pow_of_density_eq_one hB1
    rw [C.cardEB, Fintype.card_fin, he] at hh
    exact hh

end ACZ

#print axioms ACZ.PivotCertificate.equality_density_full
#print axioms ACZ.acz_equality_fullCube
