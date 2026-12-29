import ACZ.RigidityLayerGroups

open Finset
namespace ACZ
namespace Rigidity

def groupLimit (H : ℕ) : ℚ :=
  if H = 2 then p (H-1) + p H / 2 else 3/2 * p (H-1)

theorem groupLimit_nonneg (H : ℕ) : 0 ≤ groupLimit H := by
  unfold groupLimit
  split
  · exact add_nonneg (p_nonneg _) (div_nonneg (p_nonneg _) (by norm_num))
  · exact mul_nonneg (by norm_num) (p_nonneg _)

theorem groupLimit_sq_lt {H : ℕ} (hH : 2 ≤ H) : (H:ℚ)*groupLimit H^2 < 1 := by
  by_cases h : H=2
  · simpa [groupLimit, h] using (p_boundary_sq_lt hH)
  · rw [groupLimit, if_neg h]
    have hh : (3:ℚ) ≤ H := by exact_mod_cast (show 3≤H by omega)
    have hp := p_sq_upper (H-1)
    rw [Nat.cast_sub (by omega : 1≤H)] at hp
    have hnum : (9/4:ℚ)*(H:ℚ) < 3*((H:ℚ)-1)+1 := by linarith
    have hmul := mul_lt_mul_of_pos_right hnum (sq_pos_of_ne_zero (p_pos (H-1)).ne')
    norm_num at hp
    calc
      (H:ℚ)*(3/2*p (H-1))^2 = (9/4:ℚ)*(H:ℚ)*p (H-1)^2 := by ring
      _ < _ := hmul
      _ ≤ 1 := hp

theorem binom_zero_le_quarter {m : ℕ} (hm : 2≤m) :
    binomProb m 0 ≤ 1/4 := by
  have hpow : (2:ℚ)^2 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
  unfold binomProb
  rw [Nat.choose_zero_right, Nat.cast_one]
  apply (div_le_iff₀ (by positivity)).mpr
  norm_num at hpow
  linarith

/-- Analytic upper bound for two adjacent count allocations. -/
theorem group_two_binom_bound {a b i j H : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hH : 2≤H) (hij : i+j+1=H) :
    2*(binomProb a i * binomProb b (j+1) +
        binomProb a (i+1) * binomProb b j) ≤ groupLimit H := by
  by_cases hi : i=0
  · subst i
    have hj : j+1=H := by omega
    have hj' : j=H-1 := by omega
    have h₀ := binom_zero_le_quarter ha
    have h₁ := binomProb_le_p a 1
    rw [p_one] at h₁
    have h₂ : binomProb b (j+1) ≤ p H := by rw [hj]; exact binomProb_le_p _ _
    have h₃ : binomProb b j ≤ p (H-1) := by rw [hj']; exact binomProb_le_p _ _
    have hA : binomProb a 0 * binomProb b (j+1) ≤ (1/4:ℚ)*p H :=
      mul_le_mul h₀ h₂ (binomProb_nonneg _ _) (by norm_num)
    have hB : binomProb a 1 * binomProb b j ≤ (1/2:ℚ)*p (H-1) :=
      mul_le_mul h₁ h₃ (binomProb_nonneg _ _) (by norm_num)
    have he : 2*(binomProb a 0 * binomProb b (j+1)+binomProb a 1*binomProb b j)
        ≤ p (H-1)+p H/2 := by linarith
    refine he.trans ?_
    unfold groupLimit
    split
    · exact le_rfl
    · have hmono := p_antitone (show H-1≤H by omega)
      linarith
  by_cases hj : j=0
  · subst j
    have hi₁ : i+1=H := by omega
    have hi₂ : i=H-1 := by omega
    have h₀ := binom_zero_le_quarter hb
    have h₁ := binomProb_le_p b 1
    rw [p_one] at h₁
    have h₂ : binomProb a (i+1) ≤ p H := by rw [hi₁]; exact binomProb_le_p _ _
    have h₃ : binomProb a i ≤ p (H-1) := by rw [hi₂]; exact binomProb_le_p _ _
    have hA : binomProb a i * binomProb b 1 ≤ p (H-1)*(1/2:ℚ) :=
      mul_le_mul h₃ h₁ (binomProb_nonneg _ _) (p_nonneg _)
    have hB : binomProb a (i+1)*binomProb b 0 ≤ p H*(1/4:ℚ) :=
      mul_le_mul h₂ h₀ (binomProb_nonneg _ _) (p_nonneg _)
    have he : 2*(binomProb a i * binomProb b 1+binomProb a (i+1)*binomProb b 0)
        ≤ p (H-1)+p H/2 := by linarith
    refine he.trans ?_
    unfold groupLimit
    split
    · exact le_rfl
    · have hmono := p_antitone (show H-1≤H by omega)
      linarith
  have hi₁ : 2≤i+1 := by omega
  have hj₁ : 2≤j+1 := by omega
  let A₀ := binomProb a i
  let A₁ := binomProb a (i+1)
  let B₀ := binomProb b j
  let B₁ := binomProb b (j+1)
  let U := p (i+1)
  let V := p (j+1)
  have hA₁ : A₁≤U := binomProb_le_p _ _
  have hB₁ : B₁≤V := binomProb_le_p _ _
  have hA : A₀+A₁≤2*U := by
    dsimp [A₀,A₁,U]
    rw [binomProb_pascal]
    gcongr
    exact binomProb_le_p _ _
  have hB : B₀+B₁≤2*V := by
    dsimp [B₀,B₁,V]
    rw [binomProb_pascal]
    gcongr
    exact binomProb_le_p _ _
  have hA' := mul_le_mul_of_nonneg_right hA (binomProb_nonneg b (j+1))
  have hB' := mul_le_mul_of_nonneg_left hB (binomProb_nonneg a (i+1))
  have hprod : 0 ≤ (U-A₁)*(V-B₁) := mul_nonneg (sub_nonneg.mpr hA₁) (sub_nonneg.mpr hB₁)
  have he : A₀*B₁+A₁*B₀ ≤ 2*U*V := by
    change (A₀+A₁)*B₁ ≤ 2*U*B₁ at hA'
    change A₁*(B₀+B₁) ≤ A₁*(2*V) at hB'
    nlinarith only [hA',hB',hprod]
  have hUV : U*V≤p 2*p (H-1) := by
    have h := p_product_endpoint hi₁ hj₁
    have heq : i+1+(j+1)-2=H-1 := by omega
    rw [heq] at h
    exact h
  have hH3 : H≠2 := by omega
  unfold groupLimit
  rw [if_neg hH3]
  rw [p_two] at hUV
  change 2*(A₀*B₁+A₁*B₀) ≤ _
  nlinarith only [he,hUV]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A positive-density layer cannot have two large coefficient groups. -/
theorem layer_group_density_le (F : Finset (Finset α)) (T G : Finset α)
    (H : ℕ) (c m : ℚ) (b : α→ℚ) (hH : 2≤H) (hG : G⊆T)
    (hA : 2≤G.card) (hB : 2≤(T \ G).card)
    (hL : ∀ s∈F, (s∩T).card=H) (hbin : AffineBinary F c b)
    (hb : ∀ i∈T, b i = m + if i∈G then 1 else 0) :
    density F ≤ groupLimit H /2 := by
  classical
  let W := (univ : Finset α) \ T
  have hd : W.card+T.card=Fintype.card α := by
    simpa [W] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have hg : (T \ G).card + G.card = T.card :=
    Finset.card_sdiff_add_card_eq_card hG
  have hpows : (2:ℚ)^T.card = (2:ℚ)^G.card * (2:ℚ)^(T \ G).card := by
    rw [← hg, pow_add]
    ring
  have hFib : ∀ u ∈ W.powerset,
      ((RigidityFiber.fiber F W u).card:ℚ)≤groupLimit H/2*(2:ℚ)^T.card := by
    intro u hu
    obtain ⟨i,j,hij,hc⟩ := layer_fiber_count F T G H c m b hH hG hL hbin hb u
    change (RigidityFiber.fiber F W u).card ≤ _ at hc
    have hmix := group_two_binom_bound hA hB hH hij
    have hcast : ((RigidityFiber.fiber F W u).card:ℚ) ≤
        (Nat.choose G.card i : ℚ)*Nat.choose (T \ G).card (j+1) +
        (Nat.choose G.card (i+1) : ℚ)*Nat.choose (T \ G).card j := by exact_mod_cast hc
    apply (div_le_iff₀ (by positivity : 0<(2:ℚ)^T.card)).mp
    calc
      ((RigidityFiber.fiber F W u).card:ℚ)/(2:ℚ)^T.card ≤
          ((Nat.choose G.card i : ℚ)*Nat.choose (T \ G).card (j+1) +
            (Nat.choose G.card (i+1) : ℚ)*Nat.choose (T \ G).card j)/(2:ℚ)^T.card :=
        div_le_div_of_nonneg_right hcast (by positivity)
      _ = binomProb G.card i * binomProb (T \ G).card (j+1) +
          binomProb G.card (i+1) * binomProb (T \ G).card j := by
        unfold binomProb
        rw [hpows]
        have h₁ : (2:ℚ)^G.card ≠ 0 := by positivity
        have h₂ : (2:ℚ)^(T \ G).card ≠ 0 := by positivity
        field_simp
      _ ≤ groupLimit H/2 := by linarith
  have hcard := RigidityFiber.card_le_fiber_mul F W _ hFib
  unfold density
  rw [← hd, pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ _ := hcard
    _ = _ := by ring

#print axioms groupLimit_sq_lt
#print axioms group_two_binom_bound
#print axioms layer_group_density_le

end Rigidity
end ACZ
