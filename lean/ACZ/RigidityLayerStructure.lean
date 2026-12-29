import ACZ.RigidityGroupBound
import ACZ.RigidityIntercept

open Finset
namespace ACZ
namespace Rigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem square_mono_rat {x y : ℚ} (hx : 0≤x) (hxy : x≤y) :
    x^2≤y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤x+y by linarith)]

theorem layer_high_nonempty (F : Finset (Finset α)) (H : ℕ)
    (hρ : 1 < (H:ℚ)*(2*density F)^2) : F.Nonempty := by
  by_contra! h
  subst F
  simp [density] at hρ
  norm_num at hρ

theorem layer_coeff_pair (F : Finset (Finset α)) (T : Finset α)
    (H : ℕ) (c : ℚ) (b : α→ℚ) (hH : 2≤H)
    (hρ : 1 < (H:ℚ)*(2*density F)^2)
    (hL : ∀ s∈F, (s∩T).card=H) (hB : AffineBinary F c b) :
    ∀ x∈T, ∀ y∈T, b x-b y=0 ∨ b x-b y=1 ∨ b x-b y= -1 := by
  intro x hx y hy
  by_contra! hd
  obtain ⟨hd0,hd1,hdN⟩ := hd
  have hxy : x≠y := by intro h; subst y; exact hd0 (sub_self _)
  have hρ0 : 0≤2*density F := mul_nonneg (by norm_num) (density_nonneg F)
  by_cases hsmall : H≤4
  · have hsmall' : (H:ℚ)≤4 := by exact_mod_cast hsmall
    have h := layer_pair_small F T H c b hL hB hx hy hxy hd0 hd1 hdN
    have hh : 2*density F≤1/2 := by linarith
    have hs := square_mono_rat hρ0 hh
    have hz := mul_le_mul_of_nonneg_left hs (show 0≤(H:ℚ) by positivity)
    nlinarith only [hρ,hsmall',hz]
  · have hH5 : 5≤H := by omega
    have h := layer_pair_refined F T H c b hH hL hB hx hy hxy hd0 hd1 hdN
    let P := p H+p (H-1)+p (H-2)
    change density F≤P/4 at h
    have hh : 2*density F≤P/2 := by linarith
    have hs := square_mono_rat hρ0 hh
    have hz := mul_le_mul_of_nonneg_left hs (show 0≤(H:ℚ) by positivity)
    have hnum := p_three_sq_lt hH5
    change (H:ℚ)*P^2 < 4 at hnum
    nlinarith only [hρ,hz,hnum]

theorem layer_groups_exist (F : Finset (Finset α)) (T : Finset α)
    (H : ℕ) (c : ℚ) (b : α→ℚ) (hH : 2≤H)
    (hρ : 1 < (H:ℚ)*(2*density F)^2)
    (hL : ∀ s∈F, (s∩T).card=H) (hB : AffineBinary F c b) :
    ∃ (m : ℚ) (G : Finset α), G⊆T ∧
      (∀ i∈T,b i = m + if i∈G then 1 else 0) ∧
      (G.card≤1 ∨ (T \ G).card≤1) := by
  classical
  obtain ⟨s,hs⟩ := layer_high_nonempty F H hρ
  have hc : H≤T.card := by rw [← hL s hs]; exact Finset.card_le_card Finset.inter_subset_right
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let M := T.image b
  have hM : M.Nonempty := hT.image b
  let m := M.min' hM
  obtain ⟨z,hz,hzm⟩ : ∃ z∈T, b z=m :=
    Finset.mem_image.mp (Finset.min'_mem M hM)
  let G := T.filter (fun i=>b i=m+1)
  have hG : G⊆T := Finset.filter_subset _ _
  have hcoeff : ∀ i∈T, b i=m+if i∈G then 1 else 0 := by
    intro i hi
    have hmin : m≤b i := Finset.min'_le M _ (Finset.mem_image_of_mem _ hi)
    have hpair := layer_coeff_pair F T H c b hH hρ hL hB i hi z hz
    rw [hzm] at hpair
    have hor : b i=m ∨ b i=m+1 := by
      rcases hpair with he|he|he
      · left; linarith
      · right; linarith
      · exfalso; linarith
    rcases hor with he|he
    · have hg : i∉G := by
        simp [G,hi,he]
      simp [he,hg]
    · have hg : i∈G := Finset.mem_filter.mpr ⟨hi,he⟩
      simp [he,hg]
  refine ⟨m,G,hG,hcoeff,?_⟩
  by_contra! hh
  obtain ⟨hA,hB'⟩ := hh
  have h := layer_group_density_le F T G H c m b hH hG (by omega)
    (by omega) hL hB hcoeff
  have hρ0 : 0≤2*density F := mul_nonneg (by norm_num) (density_nonneg F)
  have hs := square_mono_rat hρ0 (show 2*density F≤groupLimit H by linarith)
  have hm := mul_le_mul_of_nonneg_left hs (show 0≤(H:ℚ) by positivity)
  have hnum := groupLimit_sq_lt hH
  linarith only [hm,hnum,hρ]

theorem card_inter_singleton_bit (s : Finset α) (x : α) :
    ((s∩{x}).card:ℚ)=bit s x := by
  by_cases hx : x∈s
  · have he : s∩{x}={x} := by ext i; simp; intro he; subst i; exact hx
    simp [he,bit,hx]
  · have he : s∩{x}=∅ := by ext i; simp; intro hi he; subst i; contradiction
    simp [he,bit,hx]

theorem layer_group_complement_card (s T G : Finset α) (hG : G⊆T) :
    (s∩T).card = (s∩(T \ G)).card + (s∩G).card := by
  have h := card_layer_split s T G hG
  have he : (s \ G) ∩ (T \ G)=s∩(T \ G) := by ext i; simp; tauto
  rwa [he] at h

/-- Modulo the fixed layer, the binary affine function has at most one nonzero
    layer-coordinate term. All other variation is on the free coordinates. -/
theorem layer_one_term (F : Finset (Finset α)) (T : Finset α)
    (H : ℕ) (c : ℚ) (b : α→ℚ) (hH : 2≤H)
    (hρ : 1 < (H:ℚ)*(2*density F)^2)
    (hL : ∀ s∈F, (s∩T).card=H) (hB : AffineBinary F c b) :
    (∃ C : ℚ, ∀ s∈F, affVal c b s=C+∑ i∈s \ T,b i) ∨
      (∃ x∈T, ∃ (C a:ℚ), a≠0 ∧
        ∀ s∈F, affVal c b s=C+a*bit s x+∑ i∈s \ T,b i) := by
  obtain ⟨m,G,hG,hcoeff,hsmall⟩ := layer_groups_exist F T H c b hH hρ hL hB
  rcases hsmall with hsmall | hsmall
  · by_cases hzero : G.card=0
    · have he : G=∅ := Finset.card_eq_zero.mp hzero
      left
      refine ⟨c+m*H,?_⟩
      intro s hs
      have h := eval_layer_groups c m b s T G H hG (hL s hs) hcoeff
      rw [he] at h
      simpa using h
    · have hOne : G.card=1 := by omega
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hOne
      have hxT : x∈T := hG (by simp [hx])
      right
      refine ⟨x,hxT,c+m*H,1,by norm_num,?_⟩
      intro s hs
      have h := eval_layer_groups c m b s T G H hG (hL s hs) hcoeff
      rw [hx,card_inter_singleton_bit] at h
      simpa using h
  · by_cases hzero : (T \ G).card=0
    · have he : T \ G=∅ := Finset.card_eq_zero.mp hzero
      left
      refine ⟨c+m*H+H,?_⟩
      intro s hs
      have h := eval_layer_groups c m b s T G H hG (hL s hs) hcoeff
      have hc := layer_group_complement_card s T G hG
      rw [hL s hs, he] at hc
      simp at hc
      rw [← hc] at h
      exact h
    · have hOne : (T \ G).card=1 := by omega
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hOne
      have hxT : x∈T := (Finset.mem_sdiff.mp (show x∈T \ G by simp [hx])).1
      right
      refine ⟨x,hxT,c+m*H+H,-1,by norm_num,?_⟩
      intro s hs
      have h := eval_layer_groups c m b s T G H hG (hL s hs) hcoeff
      have hc := layer_group_complement_card s T G hG
      rw [hL s hs,hx] at hc
      have hq : (H:ℚ) = ((s∩{x}).card:ℚ)+((s∩G).card:ℚ) := by exact_mod_cast hc
      rw [card_inter_singleton_bit] at hq
      linarith

#print axioms layer_coeff_pair
#print axioms layer_groups_exist
#print axioms layer_one_term

end Rigidity
end ACZ
