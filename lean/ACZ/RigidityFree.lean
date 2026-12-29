import ACZ.RigidityProject
import ACZ.FractionalFibers

open scoped BigOperators
open Finset

namespace ACZ
namespace Rigidity

open RigidityFiber WeightFibers
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem binary_square_false {c a b : ℚ} (ha : a≠0) (hb : b≠0)
    (h0 : c=0∨c=1) (h1 : c+a=0∨c+a=1)
    (h2 : c+b=0∨c+b=1) (h3 : c+a+b=0∨c+a+b=1) : False := by
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;>
    first | linarith | exact ha (by linarith) | exact hb (by linarith)

private theorem free_pair_fiber_card_le (F : Finset (Finset α)) (c : ℚ)
    (b : α→ℚ) (hb : AffineBinary F c b)
    {x y : α} (hxy : x≠y) (hx0 : b x≠0) (hy0 : b y≠0)
    (u : Finset α) :
    (fiber F (Finset.univ \ ({x,y}:Finset α)) u).card≤3 := by
  classical
  let Q : Finset α := {x,y}
  let U : Finset α := Finset.univ \ Q
  let G := (fiber F U u).image (fun s=>s∩Q)
  have hQc : Q.card=2 := by simp [Q,hxy]
  have hU : Q=Finset.univ \ U := by ext i; simp [U]
  have hinj : Set.InjOn (fun s : Finset α=>s∩Q)
      (↑(fiber F U u) : Set (Finset α)) := by
    intro s hs t ht he
    apply fiber_sdiff_inj F U u hs ht
    simpa only [traceOn_compl_eq hU] using he
  have hGc : G.card=(fiber F U u).card := Finset.card_image_of_injOn hinj
  have hGsub : G⊆Q.powerset := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  change (fiber F U u).card≤3
  rw [← hGc]
  by_contra! hn
  have hP : Q.powerset.card=4 := by rw [Finset.card_powerset,hQc]; norm_num
  have hGeq : G=Q.powerset := Finset.eq_of_subset_of_card_le hGsub (by omega)
  have hbin : ∀ v∈Q.powerset,
      c+weightSum b u+weightSum b v=0∨c+weightSum b u+weightSum b v=1 := by
    intro v hv
    rw [← hGeq] at hv
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    have hs' := mem_fiber.mp hs
    have hsum := weightSum_split b s U
    rw [hs'.2,← traceOn_compl_eq (S:=s) hU] at hsum
    have h := hb s hs'.1
    change c+weightSum b s=0∨c+weightSum b s=1 at h
    rw [hsum] at h
    simpa only [add_assoc] using h
  have h0 := hbin ∅ (by simp)
  have h1 := hbin {x} (by simp [Q])
  have h2 := hbin {y} (by simp [Q])
  have h3 := hbin Q (by simp)
  simp [weightSum] at h0 h1 h2
  have hsum : weightSum b Q=b x+b y := by simp [Q,weightSum,hxy]
  rw [hsum] at h3
  exact binary_square_false hx0 hy0 h0 h1 h2 (by simpa only [weightSum,add_assoc] using h3)

/-- Two nonzero free coefficients lose at least one of four bit states in each
    full remaining-coordinate fiber. The true layer count is preserved. -/
theorem free_pair_density_le (F : Finset (Finset α)) (T : Finset α) (H : ℕ)
    (c : ℚ) (b : α→ℚ) (hl : ∀ s∈F,(s∩T).card=H) (hb : AffineBinary F c b)
    {x y : α} (hx : x∉T) (hy : y∉T) (hxy : x≠y)
    (hx0 : b x≠0) (hy0 : b y≠0) : density F≤3*p H/4 := by
  classical
  let Q : Finset α := {x,y}
  let U : Finset α := Finset.univ \ Q
  let W : Finset α := U \ T
  let P := U.powerset.filter (fun u=>(u∩T).card=H)
  have hTU : T⊆U := by
    intro i hi
    have hix : i≠x := fun he=>hx (he ▸ hi)
    have hiy : i≠y := fun he=>hy (he ▸ hi)
    simp [U,Q,hix,hiy]
  have hzero : ∀ u∈U.powerset, (u∩T).card≠H→fiber F U u=∅ := by
    intro u hu hn
    ext s
    constructor
    · intro hs
      exfalso
      have hs' := mem_fiber.mp hs
      have he : s∩T=u∩T := by
        rw [← hs'.2]
        ext i
        simp only [Finset.mem_inter]
        constructor
        · intro h
          exact ⟨⟨h.1,hTU h.2⟩,h.2⟩
        · tauto
      exact hn (he ▸ hl s hs'.1)
    · intro hs
      simp at hs
  have hcount : (F.card:ℚ)≤3*(P.card:ℚ) := by
    calc
      (F.card:ℚ) = ∑ u ∈ U.powerset, ((fiber F U u).card:ℚ) := by
        rw [card_eq_sum_fiber F U,Nat.cast_sum]
      _ ≤ ∑ u ∈ U.powerset, (if (u∩T).card=H then (3:ℚ) else 0) := by
        apply Finset.sum_le_sum
        intro u hu
        by_cases he : (u∩T).card=H
        · rw [if_pos he]
          exact_mod_cast (free_pair_fiber_card_le F c b hb hxy hx0 hy0 u)
        · rw [if_neg he,hzero u hu he]
          simp
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [P,nsmul_eq_mul,mul_comm]
  have hP : P.card≤T.card.choose H*2^W.card := by
    exact card_rank_slice_le P T U H
      (fun s hs=>Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
      (fun s hs=>(Finset.mem_filter.mp hs).2)
  have hPc : (P.card:ℚ) ≤ (T.card.choose H:ℚ)*(2:ℚ)^W.card := by
    exact_mod_cast hP
  have hB := (div_le_iff₀ (by positivity : 0<(2:ℚ)^T.card)).mp
    (binomProb_le_p T.card H)
  unfold binomProb at hB
  have hN : Fintype.card α=T.card+W.card+2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hTU
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
    have hQc : Q.card=2 := by simp [Q,hxy]
    change W.card+T.card=U.card at h1
    change U.card+Q.card=(Finset.univ:Finset α).card at h2
    rw [Finset.card_univ] at h2
    omega
  unfold density
  rw [hN,pow_add,pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 3*((T.card.choose H:ℚ)*(2:ℚ)^W.card) := hcount.trans
      (mul_le_mul_of_nonneg_left hPc (by norm_num))
    _ ≤ 3*((p H*(2:ℚ)^T.card)*(2:ℚ)^W.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (by positivity)) (by norm_num)
    _ = _ := by ring

private theorem bit_of_pair_fiber {F : Finset (Finset α)} {Q u s : Finset α}
    (hs : s∈fiber F Q u) {x : α} (hx : x∈Q) : bit s x=bit u x := by
  have h := congrArg (fun t : Finset α=>x∈t) (mem_fiber.mp hs).2
  have he : x∈s ↔ x∈u := by simpa [hx] using iff_of_eq h
  unfold bit
  by_cases hxs : x∈s
  · have hxu := he.mp hxs
    simp [hxs,hxu]
  · have hxu : x∉u := fun hu=>hxs (he.mpr hu)
    simp [hxs,hxu]

private theorem affine_pair_missing (F : Finset (Finset α)) (c a b : ℚ) {x y : α}
    (hxy : x≠y) (ha : a≠0) (hb : b≠0)
    (hf : ∀ s∈F,c+a*bit s x+b*bit s y=0∨c+a*bit s x+b*bit s y=1) :
    fiber F {x,y} ∅=∅∨fiber F {x,y} {x}=∅∨fiber F {x,y} {y}=∅∨fiber F {x,y} {x,y}=∅ := by
  by_cases h0 : fiber F {x,y} ∅=∅
  · exact Or.inl h0
  by_cases h1 : fiber F {x,y} {x}=∅
  · exact Or.inr (Or.inl h1)
  by_cases h2 : fiber F {x,y} {y}=∅
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : fiber F {x,y} {x,y}=∅
  · exact Or.inr (Or.inr (Or.inr h3))
  exfalso
  have hbin : ∀ u : Finset α, fiber F {x,y} u ≠ ∅ →
      c+a*bit u x+b*bit u y=0∨c+a*bit u x+b*bit u y=1 := by
    intro u hu
    obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr hu
    have h := hf s (mem_fiber.mp hs).1
    rwa [bit_of_pair_fiber hs (by simp : x∈({x,y}:Finset α)),
      bit_of_pair_fiber hs (by simp : y∈({x,y}:Finset α))] at h
  have B0 := hbin ∅ h0
  have B1 := hbin {x} h1
  have B2 := hbin {y} h2
  have B3 := hbin {x,y} h3
  apply binary_square_false ha hb
  · simpa [bit] using B0
  · simpa [bit,hxy.symm] using B1
  · simpa [bit,hxy] using B2
  · simpa [bit] using B3

/-- After the layer coefficients have been reduced, a genuine mixed
    one-layer-bit / one-free-bit restriction loses at least one pair state. -/
theorem layer_free_pair_density_le (F : Finset (Finset α)) (T : Finset α) (H : ℕ)
    (c a b : ℚ) (hH : 1≤H) (hl : ∀ s∈F,(s∩T).card=H)
    {x y : α} (hf : ∀ s∈F,c+a*bit s x+b*bit s y=0∨c+a*bit s x+b*bit s y=1)
    (hx : x∈T) (hy : y∉T) (hxy : x≠y) (ha : a≠0) (hb : b≠0) :
    density F≤(p (H-1)+p H/2)/2 := by
  classical
  let Q : Finset α := {x,y}
  let U : Finset α := Finset.univ \ Q
  let D : Finset α := T \ Q
  let W : Finset α := U \ D
  let C : ℚ := (2:ℚ)^(D.card+W.card)
  have hDU : D⊆U := by
    intro i hi
    simp only [D,U,Finset.mem_sdiff,Finset.mem_univ,true_and] at hi ⊢
    exact hi.2
  have hcap : ∀ (u : Finset α) (k : ℕ), (u∩T).card=k →
      ((fiber F Q u).card:ℚ) ≤ C*p (H-k) := by
    intro u k hk
    have hc := card_fiber_rank_slice_le F Q u D U (H-k)
      (fun s hs i hi=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩)
      (by
        intro s hs
        have hsplit := Finset.card_sdiff_add_card_inter (s∩T) Q
        have h1 : (s∩T) \ Q=(s \ Q)∩D := by ext i; simp [D]; tauto
        have h2 : (s∩T)∩Q=(s∩Q)∩T := by ext i; simp; tauto
        have hs' := mem_fiber.mp hs
        rw [h1,h2,hs'.2,hk,hl s hs'.1] at hsplit
        omega)
    have hq : ((fiber F Q u).card:ℚ)≤(D.card.choose (H-k):ℚ)*(2:ℚ)^W.card := by
      exact_mod_cast hc
    have hB := (div_le_iff₀ (by positivity : 0<(2:ℚ)^D.card)).mp
      (binomProb_le_p D.card (H-k))
    unfold binomProb at hB
    calc
      _ ≤ (p (H-k)*(2:ℚ)^D.card)*(2:ℚ)^W.card :=
        hq.trans (mul_le_mul_of_nonneg_right hB (by positivity))
      _ = _ := by unfold C; rw [pow_add]; ring
  have h0 := hcap ∅ 0 (by simp)
  have h1 := hcap {x} 1 (by simp [hx])
  have h2 := hcap {y} 0 (by simp [hy])
  have hQT : Q∩T={x} := by
    ext i
    by_cases hix : i=x
    · subst i; simp [Q,hx]
    · by_cases hiy : i=y
      · subst i; simp [Q,hy,hxy.symm]
      · simp [Q,hix,hiy]
  have h3 := hcap Q 1 (by simp [hQT])
  simp only [Nat.sub_zero] at h0 h2
  have hsum : (F.card:ℚ)=((fiber F Q ∅).card:ℚ)+
      ((fiber F Q {x}).card:ℚ)+((fiber F Q {y}).card:ℚ)+((fiber F Q Q).card:ℚ) :=
    by exact_mod_cast (card_four_fibers F x y hxy)
  have hmono : C*p H≤C*p (H-1) :=
    mul_le_mul_of_nonneg_left (p_antitone (by omega)) (by unfold C; positivity)
  have hcard : (F.card:ℚ)≤C*(2*p (H-1)+p H) := by
    rcases affine_pair_missing F c a b hxy ha hb hf with he|he|he|he
    · change fiber F Q ∅=∅ at he
      rw [he,Finset.card_empty,Nat.cast_zero] at hsum
      linarith only [hsum,h1,h2,h3]
    · change fiber F Q {x}=∅ at he
      rw [he,Finset.card_empty,Nat.cast_zero] at hsum
      linarith only [hsum,h0,h2,h3,hmono]
    · change fiber F Q {y}=∅ at he
      rw [he,Finset.card_empty,Nat.cast_zero] at hsum
      linarith only [hsum,h0,h1,h3]
    · change fiber F Q Q=∅ at he
      rw [he,Finset.card_empty,Nat.cast_zero] at hsum
      linarith only [hsum,h0,h1,h2,hmono]
  have hN : Fintype.card α=D.card+W.card+2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hDU
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
    have hQc : Q.card=2 := by simp [Q,hxy]
    change W.card+D.card=U.card at h1
    change U.card+Q.card=(Finset.univ:Finset α).card at h2
    rw [Finset.card_univ] at h2
    omega
  unfold density
  rw [hN,pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ C*(2*p (H-1)+p H) := hcard
    _ = _ := by unfold C; ring

#print axioms free_pair_density_le
#print axioms layer_free_pair_density_le

end Rigidity
end ACZ

