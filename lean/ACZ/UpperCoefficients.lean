import ACZ.Pivots
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ACZ

open scoped BigOperators

theorem PivotCertificate.exists_large_residual {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (C : PivotCertificate l A B) :
    ∃ t ∈ C.K, (l : ℚ) ≤ (C.K.card : ℚ) * (C.r t * C.s t) := by
  classical
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image C.K (fun i => C.r i * C.s i)
    C.nonemptyK
  refine ⟨t, ht, ?_⟩
  rw [← C.residual]
  calc
    (∑ i ∈ C.K, C.r i * C.s i) ≤ ∑ i ∈ C.K, C.r t * C.s t :=
      Finset.sum_le_sum (fun i hi => hmax i hi)
    _ = (C.K.card : ℚ) * (C.r t * C.s t) := by simp

theorem sum_mul_single_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℚ) (i : ι) :
    (∑ j, w j * (Pi.single i (1 : ℚ) : ι → ℚ) j) = w i := by
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']

theorem sum_single_mul_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℚ) (i : ι) :
    (∑ j, (Pi.single i (1 : ℚ) : ι → ℚ) j * w j) = w i := by
  simp [mul_comm, sum_mul_single_rat]

theorem PivotCertificate.singleton_coefficients {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (C : PivotCertificate l A B)
    (t : α) (hK : C.K = {t}) :
    C.r t * C.s t = (l : ℚ) ∧
      (∀ j, C.f0 j = - C.r t * C.b t j) ∧
      (∀ i, C.g0 i = - C.s t * C.a t i) ∧
      ∀ i j, C.f j i + C.g i j = - C.a t i * C.b t j := by
  classical
  have hc := C.residual
  rw [hK, Finset.sum_singleton] at hc
  have hf : ∀ j, C.f0 j = - C.r t * C.b t j := by
    intro j
    have h := C.identity (fun _ => 0) (Pi.single j (1 : ℚ))
    rw [hK, Finset.sum_singleton] at h
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      sum_mul_single_rat] at h
    nlinarith only [h, hc]
  have hg : ∀ i, C.g0 i = - C.s t * C.a t i := by
    intro i
    have h := C.identity (Pi.single i (1 : ℚ)) (fun _ => 0)
    rw [hK, Finset.sum_singleton] at h
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      sum_mul_single_rat, sum_single_mul_rat] at h
    nlinarith only [h, hc]
  refine ⟨hc, hf, hg, ?_⟩
  intro i j
  have hh := C.identity (Pi.single i (1 : ℚ)) (Pi.single j (1 : ℚ))
  rw [hK, Finset.sum_singleton] at hh
  simp only [sum_mul_single_rat, sum_single_mul_rat] at hh
  nlinarith only [hh, hc, hf j, hg i]

end ACZ

#print axioms ACZ.PivotCertificate.exists_large_residual
#print axioms ACZ.PivotCertificate.singleton_coefficients
