import ACZ.RigidityProject
import ACZ.FractionalFibers
import ACZ.HeavyRank

open Finset
namespace ACZ
namespace Rigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem square_mono_rat {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x^2 ≤ y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)]

theorem affine_intercept_bound (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ)
    (ha : ∀ i, |a i| ≤ 1) (hf : AffineBinary E r a) :
    density E ≤ 2 * p (Nat.ceil |r|) := by
  let S := supportNorm r a
  let w : S → ℚ := fun i => wNorm r a i
  have hp : ∀ i : S, 0 < w i := fun i => (mem_supportNorm r a i).mp i.property
  have hw : ∀ i : S, w i ≤ 1 := fun i => norm_weight_le_one r a ha i
  have h₀ := density_norm_le_level E r a hf
  have h₁ := weighted_level_density_le (w := w) (H := normTarget r a) hp hw
  have h₂ := p_antitone (Nat.ceil_mono (normTarget_ge r a))
  change density E / 2 ≤ density (weightedLevel w (normTarget r a)) at h₀
  linarith

theorem normalized_weights_unit (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ)
    (ha : ∀ i, |a i| ≤ 1) (hr : 1 < |r|)
    (hρ : 1 < |r| * density E ^ 2) (hf : AffineBinary E r a) :
    ∀ i : Option α, wNorm r a i = 0 ∨ wNorm r a i = 1 := by
  classical
  let S := supportNorm r a
  let w : S → ℚ := fun i => wNorm r a i
  let H := normTarget r a
  let K := |r|
  let ρ := density E
  have hK : 0 ≤ K := abs_nonneg _
  have hH : K ≤ H := normTarget_ge r a
  have hρ0 : 0 ≤ ρ := density_nonneg E
  have hρ' : 1 < K * ρ^2 := hρ
  have hp : ∀ i : S, 0 < w i := fun i => (mem_supportNorm r a i).mp i.property
  have hw : ∀ i : S, w i ≤ 1 := fun i => norm_weight_le_one r a ha i
  have hd : ρ / 2 ≤ density (weightedLevel w H) :=
    density_norm_le_level E r a hf
  have hlo : ∀ i : S, 1/2 < w i := by
    intro x
    by_contra! hx
    let m := (Finset.univ.filter (fun i : S => 1/2 < w i)).card
    have hlight := WeightFibers.weightedHeavyLight_density_le (w := w) (H := H) hp x hx
    change density (weightedLevel w H) ≤ p ((m+1)/2)/2 at hlight
    by_cases hm : 2*K/3 ≤ (m : ℚ)
    · let t := (m+1)/2
      have hmnat : m ≤ 2*t := by dsimp [t]; omega
      have hmq : (m:ℚ) ≤ 2*(t:ℚ) := by exact_mod_cast hmnat
      have hKt : K ≤ 3*(t:ℚ)+1 := by linarith
      have hρp : ρ ≤ p t := by linarith
      have hs := square_mono_rat hρ0 hρp
      have h₁ := mul_le_mul_of_nonneg_left hs hK
      have h₂ := mul_le_mul_of_nonneg_right hKt (sq_nonneg (p t))
      exact (not_lt_of_ge (h₁.trans (h₂.trans (p_sq_upper t)))) hρ'
    · have hm' : (m : ℚ) < 2*K/3 := lt_of_not_ge hm
      let R := Nat.ceil (2*H-(m:ℚ))
      have hR : 4*K ≤ 3*(R:ℚ)+1 := by
        have h := Nat.le_ceil (2*H-(m:ℚ))
        change 2*H-(m:ℚ) ≤ (R:ℚ) at h
        linarith
      have hrank := WeightFibers.weightedHeavyRank_density_le (w := w) (H := H) hp hw
      change density (weightedLevel w H) ≤ p R at hrank
      have hρp : ρ ≤ 2*p R := by linarith
      have hs := square_mono_rat hρ0 hρp
      have h₁ := mul_le_mul_of_nonneg_left hs hK
      have h₂ := mul_le_mul_of_nonneg_right hR (sq_nonneg (p R))
      have hb := p_sq_upper R
      nlinarith [hρ', h₁, h₂, hb]
  have hunit : ∀ i : S, w i = 1 := by
    intro x
    by_contra! hx
    have hxhi : w x < 1 := lt_of_le_of_ne (hw x) hx
    by_cases hsmall : K ≤ 4
    · have hx' : x.val ≠ none := by
        intro h
        have he : w x = 1 := by
          change wNorm r a x.val = 1
          rw [h,wNorm_none]
        exact hx he
      obtain ⟨i, hi⟩ : ∃ i : α, x.val = some i := by
        cases h : x.val with
        | none => exact (hx' h).elim
        | some i => exact ⟨i, rfl⟩
      have he : w x = |a i| := by
        change wNorm r a x.val = |a i|
        rw [hi, wNorm_some]
      have hne0 : a i ≠ 0 := by
        intro h
        rw [h,abs_zero] at he
        linarith [hp x]
      have hne1 : a i ≠ 1 := by
        intro h
        rw [h,abs_one] at he
        exact hx he
      have hneN : a i ≠ -1 := by
        intro h
        rw [h,abs_neg,abs_one] at he
        exact hx he
      have hh := density_le_half_of_nonunit E r a hf i hne0 hne1 hneN
      change ρ ≤ 1/2 at hh
      have hsq := square_mono_rat hρ0 hh
      norm_num at hsq
      have h₁ := mul_le_mul_of_nonneg_left hsq hK
      nlinarith
    · have hlarge : 4 < K := lt_of_not_ge hsmall
      let R := Nat.ceil K
      have hR5 : 5 ≤ R := by
        exact Nat.add_one_le_ceil_iff.mpr (by simpa using hlarge)
      let y : S := ⟨none, (mem_supportNorm r a none).mpr (by rw [wNorm_none]; norm_num)⟩
      have hy : w y = 1 := wNorm_none r a
      have hxy : x ≠ y := by
        intro h
        exact hx (h ▸ hy)
      have hRh : (R : ℚ)-1 < H := by
        have h := Nat.ceil_lt_add_one hK
        change (R:ℚ) < K+1 at h
        linarith
      have hfrac := WeightFibers.weightedFractional_density_le
        (w := w) (H := H) (R := R) x y hxy (hlo x) hxhi hy hlo hw hR5 hRh
      let P := p R+p (R-1)+p (R-2)
      change density (weightedLevel w H) ≤ P/4 at hfrac
      have hρp : ρ ≤ P/2 := by linarith
      have hs := square_mono_rat hρ0 hρp
      have hKR : K ≤ (R:ℚ) := Nat.le_ceil K
      have h₁ := mul_le_mul_of_nonneg_left hs hK
      have h₂ := mul_le_mul_of_nonneg_right hKR (sq_nonneg (P/2))
      have hb := p_three_sq_lt hR5
      change (R:ℚ)*P^2 < 4 at hb
      nlinarith [h₁,h₂,hb,hρ']
  intro i
  by_cases hi : i ∈ supportNorm r a
  · right
    exact hunit ⟨i,hi⟩
  · left
    exact norm_zero_outside r a i hi

theorem affine_coefficients_unit (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ)
    (ha : ∀ i, |a i| ≤ 1) (hr : 1 < |r|)
    (hρ : 1 < |r| * density E ^ 2) (hf : AffineBinary E r a) :
    ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1 := by
  intro i
  have hh := normalized_weights_unit E r a ha hr hρ hf (some i)
  rw [wNorm_some] at hh
  rcases hh with hh | hh
  · left
    exact abs_eq_zero.mp hh
  · right
    by_cases hi : 0 ≤ a i
    · left
      rwa [abs_of_nonneg hi] at hh
    · right
      rw [abs_of_neg (lt_of_not_ge hi)] at hh
      linarith

#print axioms affine_intercept_bound
#print axioms normalized_weights_unit
#print axioms affine_coefficients_unit

end Rigidity
end ACZ
