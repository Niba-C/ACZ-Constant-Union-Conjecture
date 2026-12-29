import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum

namespace ACZ

/-- The honest fair-binomial mass, with zero outside its natural support. -/
def binomProb (m t : ℕ) : ℚ := (m.choose t : ℚ) / 2^m

/-- The central fair-binomial density. -/
def p (t : ℕ) : ℚ := ((2*t).choose t : ℚ) / 4^t

@[simp] theorem p_zero : p 0 = 1 := by
  norm_num [p]

@[simp] theorem p_one : p 1 = 1/2 := by
  norm_num [p, Nat.choose]

@[simp] theorem p_two : p 2 = 3/8 := by
  norm_num [p, Nat.choose]

theorem p_pos (t : ℕ) : 0 < p t := by
  unfold p
  exact div_pos (by exact_mod_cast (Nat.choose_pos (n := 2*t) (k := t) (by omega)))
    (by positivity)

theorem p_nonneg (t : ℕ) : 0 ≤ p t := (p_pos t).le

theorem binomProb_nonneg (m t : ℕ) : 0 ≤ binomProb m t := by
  unfold binomProb
  exact div_nonneg (by exact_mod_cast Nat.zero_le (m.choose t)) (by positivity)

theorem p_step (t : ℕ) :
    p (t+1) = ((2*(t:ℚ)+1)/(2*(t:ℚ)+2))*p t := by
  have h0 : (2*t).choose t * (2*t+1) =
      (2*t+1).choose t * (t+1) := by
    simpa only [show 2*t+1-t=t+1 by omega] using Nat.choose_mul_succ_eq (2*t) t
  have h1 : (2*(t+1)).choose (t+1) = 2*((2*t+1).choose t) := by
    rw [show 2*(t+1)=2*t+1+1 by omega, Nat.choose_succ_succ',
      Nat.choose_symm_half t]
    omega
  have h0' : ((2*t).choose t : ℚ)*(2*(t:ℚ)+1) =
      ((2*t+1).choose t : ℚ)*((t:ℚ)+1) := by
    exact_mod_cast h0
  have h1' : ((2*(t+1)).choose (t+1):ℚ)/4 =
      ((2*(t:ℚ)+1)/(2*(t:ℚ)+2))*((2*t).choose t:ℚ) := by
    rw [h1]
    push_cast
    have hn : 2*(t:ℚ)+2 ≠ 0 := by positivity
    field_simp
    nlinarith only [h0']
  calc
    p (t+1) = (((2*(t+1)).choose (t+1):ℚ)/4)/4^t := by
      unfold p
      rw [pow_succ]
      ring
    _ = (((2*(t:ℚ)+1)/(2*(t:ℚ)+2))*((2*t).choose t:ℚ))/4^t := by rw [h1']
    _ = ((2*(t:ℚ)+1)/(2*(t:ℚ)+2))*p t := by unfold p; ring

theorem p_strictAnti : StrictAnti p := by
  apply strictAnti_nat_of_succ_lt
  intro t
  rw [p_step]
  have h : (2*(t:ℚ)+1)/(2*(t:ℚ)+2) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  simpa only [one_mul] using mul_lt_mul_of_pos_right h (p_pos t)

theorem p_antitone : Antitone p := p_strictAnti.antitone

theorem p_sq_upper (t : ℕ) : (3*(t:ℚ)+1)*p t^2 ≤ 1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    push_cast
    rw [p_step, mul_pow, ← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right _ (sq_nonneg (p t))) ih
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    have ht : (0:ℚ) ≤ t := by positivity
    nlinarith only [ht]

theorem p_sq_strictMono : StrictMono (fun t : ℕ => (t:ℚ)*p t^2) := by
  apply strictMono_nat_of_lt_succ
  intro t
  change (t:ℚ)*p t^2 < ((t+1:ℕ):ℚ)*p (t+1)^2
  push_cast
  rw [p_step, mul_pow, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (pow_pos (p_pos t) 2)
  rw [div_pow, ← mul_div_assoc]
  apply (lt_div_iff₀ (by positivity)).2
  have ht : (0:ℚ) ≤ t := by positivity
  nlinarith only [ht]

theorem p_sq_lower {t : ℕ} (ht : 0<t) : 1 ≤ 4*(t:ℚ)*p t^2 := by
  have h := p_sq_strictMono.monotone (show 1≤t by omega)
  change (1:ℚ)*p 1^2 ≤ (t:ℚ)*p t^2 at h
  norm_num at h
  linarith

theorem binomProb_diag (t : ℕ) : binomProb (2*t) t = p t := by
  unfold binomProb p
  rw [pow_mul]
  norm_num

theorem binomProb_step {m t : ℕ} (ht : t ≤ m) :
    (2*((m:ℚ)+1-(t:ℚ)))*binomProb (m+1) t =
      ((m:ℚ)+1)*binomProb m t := by
  have h : (m.choose t:ℚ)*((m:ℚ)+1) =
      ((m+1).choose t:ℚ)*((m:ℚ)+1-(t:ℚ)) := by
    have H : (m.choose t:ℚ)*((m+1:ℕ):ℚ) =
        ((m+1).choose t:ℚ)*((m+1-t:ℕ):ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq m t
    push_cast [Nat.cast_sub (show t≤m+1 by omega)] at H
    exact H
  calc
    _ = ((m:ℚ)+1-(t:ℚ))*((m+1).choose t:ℚ)/2^m := by
      unfold binomProb
      rw [pow_succ]
      ring
    _ = ((m:ℚ)+1)*(m.choose t:ℚ)/2^m := by
      congr 1
      nlinarith only [h]
    _ = _ := by unfold binomProb; ring

private theorem binomProb_inc {m t : ℕ} (ht : t≤m) (hm : m<2*t) :
    binomProb m t ≤ binomProb (m+1) t := by
  have htc : (t:ℚ)≤m := by exact_mod_cast ht
  have hmc : (m:ℚ)+1≤2*(t:ℚ) := by exact_mod_cast (show m+1≤2*t by omega)
  have ha : 0 < 2*((m:ℚ)+1-(t:ℚ)) := by linarith
  have hb : 2*((m:ℚ)+1-(t:ℚ)) ≤ (m:ℚ)+1 := by linarith
  have hc := mul_le_mul_of_nonneg_right hb (binomProb_nonneg m t)
  rw [← binomProb_step ht] at hc
  by_contra! hn
  have hp := mul_pos ha (sub_pos.mpr hn)
  nlinarith only [hc,hp]

private theorem binomProb_dec {m t : ℕ} (hm : 2*t≤m) :
    binomProb (m+1) t ≤ binomProb m t := by
  have ht : t≤m := by omega
  have htc : (t:ℚ)≤m := by exact_mod_cast ht
  have hmc : 2*(t:ℚ)≤m := by exact_mod_cast hm
  have ha : 0 < 2*((m:ℚ)+1-(t:ℚ)) := by linarith
  have hb : (m:ℚ)+1 ≤ 2*((m:ℚ)+1-(t:ℚ)) := by linarith
  have hc := mul_le_mul_of_nonneg_right hb (binomProb_nonneg m t)
  rw [← binomProb_step ht] at hc
  by_contra! hn
  have hp := mul_pos ha (sub_pos.mpr hn)
  nlinarith only [hc,hp]

private theorem binomProb_inc_range {a b t : ℕ} (hta : t≤a) (hab : a≤b)
    (hbt : b≤2*t) : binomProb a t ≤ binomProb b t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := ih (by omega) (by omega)
    exact hh.trans (by simpa only [Nat.add_succ] using
      (binomProb_inc (m:=a+k) (t:=t) (by omega) (by omega)))

private theorem binomProb_dec_range {a b t : ℕ} (hta : 2*t≤a) (hab : a≤b) :
    binomProb b t ≤ binomProb a t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := binomProb_dec (m:=a+k) (t:=t) (by omega)
    simpa only [Nat.add_succ] using hh.trans (ih (by omega))

theorem binomProb_le_p (m t : ℕ) : binomProb m t ≤ p t := by
  by_cases h : m<t
  · unfold binomProb
    rw [Nat.choose_eq_zero_of_lt h]
    simpa using p_nonneg t
  · rw [← binomProb_diag]
    by_cases h' : m≤2*t
    · exact binomProb_inc_range (by omega) h' le_rfl
    · exact binomProb_dec_range le_rfl (by omega)

theorem binomProb_peak (m t : ℕ) : binomProb m t ≤ p ((m+1)/2) := by
  have h : binomProb m t ≤ binomProb m (m/2) := by
    unfold binomProb
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle t m)
      (by positivity)
  apply h.trans
  by_cases hh : m % 2 = 0
  · rw [show (m+1)/2=m/2 by omega]
    exact binomProb_le_p m (m/2)
  · have hm : m=2*(m/2)+1 := by omega
    have hs : (m+1)/2=m/2+1 := by omega
    have heq : m.choose (m/2)=m.choose ((m+1)/2) := by
      rw [hs]
      have H := (Nat.choose_symm_half (m/2)).symm
      rw [← hm] at H
      exact H
    unfold binomProb
    rw [heq]
    exact binomProb_le_p m ((m+1)/2)

theorem binomProb_pascal (m i : ℕ) :
    binomProb m i + binomProb m (i+1) = 2*binomProb (m+1) (i+1) := by
  unfold binomProb
  rw [Nat.choose_succ_succ', pow_succ]
  push_cast
  ring

private theorem p_product_step {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    p a * p b ≤ p (a-1) * p (b+1) := by
  cases a with
  | zero => omega
  | succ a =>
    change p (a+1)*p b ≤ p a*p (b+1)
    rw [p_step a, p_step b]
    have h : (a:ℚ) ≤ b := by exact_mod_cast (show a≤b by omega)
    have hr : (2*(a:ℚ)+1)/(2*(a:ℚ)+2) ≤ (2*(b:ℚ)+1)/(2*(b:ℚ)+2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [h]
    calc
      _ = ((2*(a:ℚ)+1)/(2*(a:ℚ)+2))*(p a*p b) := by ring
      _ ≤ ((2*(b:ℚ)+1)/(2*(b:ℚ)+2))*(p a*p b) :=
        mul_le_mul_of_nonneg_right hr (mul_nonneg (p_nonneg a) (p_nonneg b))
      _ = _ := by ring

private theorem p_product_endpoint_ordered {i j : ℕ} (hi : 2≤i) (hij : i≤j) :
    p i * p j ≤ p 2 * p (i+j-2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k generalizing j with
  | zero => simpa only [Nat.add_zero, show 2+j-2=j by omega] using
      (le_rfl : p 2*p j ≤ p 2*p j)
  | succ k ih =>
    calc
      _ ≤ p (2+k)*p (j+1) := by
        simpa only [show 2+(k+1)-1=2+k by omega] using
          (p_product_step (a:=2+(k+1)) (b:=j) (by omega) hij)
      _ ≤ p 2*p (2+k+(j+1)-2)  := ih (by omega) (by omega)
      _ = _ := by rw [show 2+k+(j+1)-2=2+(k+1)+j-2 by omega]

theorem p_product_endpoint {i j : ℕ} (hi : 2≤i) (hj : 2≤j) :
    p i * p j ≤ p 2 * p (i+j-2) := by
  by_cases h : i≤j
  · exact p_product_endpoint_ordered hi h
  · rw [mul_comm (p i) (p j), Nat.add_comm i j]
    exact p_product_endpoint_ordered hj (by omega)

/-- Square bound for a scaled sum without square roots. -/
theorem scaled_sum_sq_le {K x y a b : ℚ} (hK : 0<K) (hx : 0≤x)
    (hy : 0≤y) (ha : 0≤a) (hb : 0≤b)
    (h1 : K*x^2≤a^2) (h2 : K*y^2≤b^2) :
    K*(x+y)^2≤(a+b)^2 := by
  have hm := mul_le_mul h1 h2 (show 0≤K*y^2 by positivity) (sq_nonneg a)
  have hxy : K*x*y≤a*b := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn)
      (show 0<K*x*y+a*b by linarith [mul_nonneg ha hb])
    nlinarith only [hm, hp]
  nlinarith only [h1,h2,hxy]

private theorem p_scaled_sq {m : ℕ} {K a : ℚ}
    (ha : K≤a^2*(3*(m:ℚ)+1)) : K*p m^2≤a^2 := by
  calc
    K*p m^2 ≤ (a^2*(3*(m:ℚ)+1))*p m^2 :=
      mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ = a^2*((3*(m:ℚ)+1)*p m^2) := by ring
    _ ≤ a^2*1 := mul_le_mul_of_nonneg_left (p_sq_upper m) (sq_nonneg _)
    _ = a^2 := by ring

theorem p_three_sq_lt {R : ℕ} (hR : 5≤R) :
    (R:ℚ)*(p R+p (R-1)+p (R-2))^2 < 4 := by
  have hc : (5:ℚ)≤R := by exact_mod_cast hR
  have hA : (R:ℚ)*p R^2≤(3/5:ℚ)^2 :=
    p_scaled_sq (m:=R) (by nlinarith only [hc])
  have hB : (R:ℚ)*p (R-1)^2≤(5/8:ℚ)^2 :=
    p_scaled_sq (m:=R-1) (by rw [Nat.cast_sub (by omega : 1≤R)]; nlinarith only [hc])
  have hC : (R:ℚ)*p (R-2)^2≤(3/4:ℚ)^2 :=
    p_scaled_sq (m:=R-2) (by rw [Nat.cast_sub (by omega : 2≤R)]; nlinarith only [hc])
  have hAB := scaled_sum_sq_le (K:=(R:ℚ)) (by exact_mod_cast (show 0<R by omega))
    (p_nonneg R) (p_nonneg (R-1)) (by norm_num : 0≤(3/5:ℚ))
    (by norm_num : 0≤(5/8:ℚ)) hA hB
  have hABC := scaled_sum_sq_le (K:=(R:ℚ)) (by exact_mod_cast (show 0<R by omega))
    (add_nonneg (p_nonneg R) (p_nonneg (R-1))) (p_nonneg (R-2))
    (by norm_num : 0≤(3/5:ℚ)+5/8) (by norm_num : 0≤(3/4:ℚ)) hAB hC
  exact hABC.trans_lt (by norm_num)

theorem p_boundary_sq_lt {H : ℕ} (hH : 2≤H) :
    (H:ℚ)*(p (H-1)+p H/2)^2 < 1 := by
  by_cases hh : H=2
  · subst H
    norm_num
  have hc : (3:ℚ)≤H := by exact_mod_cast (show 3≤H by omega)
  have hA : (H:ℚ)*p (H-1)^2≤(2/3:ℚ)^2 :=
    p_scaled_sq (m:=H-1) (by rw [Nat.cast_sub (by omega : 1≤H)]; nlinarith only [hc])
  have hB0 : (H:ℚ)*p H^2≤(3/5:ℚ)^2 :=
    p_scaled_sq (m:=H) (by nlinarith only [hc])
  have hB : (H:ℚ)*(p H/2)^2≤(3/10:ℚ)^2 := by nlinarith only [hB0]
  have h := scaled_sum_sq_le (K:=(H:ℚ)) (by exact_mod_cast (show 0<H by omega))
    (p_nonneg (H-1)) (div_nonneg (p_nonneg H) (by norm_num))
    (by norm_num : 0≤(2/3:ℚ)) (by norm_num : 0≤(3/10:ℚ)) hA hB
  exact h.trans_lt (by norm_num)

#print axioms p_step
#print axioms p_sq_upper
#print axioms p_sq_strictMono
#print axioms p_sq_lower
#print axioms binomProb_le_p
#print axioms binomProb_peak
#print axioms binomProb_pascal
#print axioms p_product_endpoint
#print axioms p_three_sq_lt
#print axioms p_boundary_sq_lt

end ACZ



