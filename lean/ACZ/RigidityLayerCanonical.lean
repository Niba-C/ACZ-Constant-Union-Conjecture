import ACZ.RigidityLayerStructure
import ACZ.RigidityFree

open Finset
namespace ACZ
namespace Rigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem sq_le_rat {x y : ℚ} (hx : 0≤x) (hxy : x≤y) : x^2≤y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤x+y by linarith)]

/-- There cannot be two free nonzero slopes; the entire free contribution
    is constant zero or a single bit term. -/
theorem free_one_term (F : Finset (Finset α)) (T : Finset α) (H : ℕ)
    (c : ℚ) (b : α→ℚ) (hρ : 1<(H:ℚ)*(2*density F)^2)
    (hL : ∀ s∈F, (s∩T).card=H) (hB : AffineBinary F c b) :
    (∀ s∈F, (∑ i∈s \ T,b i)=0) ∨
      (∃ y∉T, b y≠0 ∧ ∀ s∈F, (∑ i∈s \ T,b i)=b y*bit s y) := by
  classical
  let U := Finset.univ.filter (fun i : α => i∉T ∧ b i≠0)
  have hm : ∀ i : α, i∈U ↔ i∉T ∧ b i≠0 := by
    intro i; simp [U]
  have hU : U.card≤1 := by
    by_contra! h
    obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp h
    have hx' := (hm x).mp hx
    have hy' := (hm y).mp hy
    have hd := free_pair_density_le F T H c b hL hB hx'.1 hy'.1 hxy hx'.2 hy'.2
    have hρ0 : 0≤2*density F := mul_nonneg (by norm_num) (density_nonneg F)
    have hs := sq_le_rat hρ0 (show 2*density F≤3/2*p H by linarith)
    have hmul := mul_le_mul_of_nonneg_left hs (show 0≤(H:ℚ) by positivity)
    have hnum : (9/4:ℚ)*(H:ℚ) < 3*(H:ℚ)+1 := by
      have hH0 : 0 ≤ (H:ℚ) := by positivity
      linarith
    have hnum' := mul_lt_mul_of_pos_right hnum (sq_pos_of_ne_zero (p_pos H).ne')
    have hp := p_sq_upper H
    nlinarith only [hmul,hnum',hp,hρ]
  by_cases hzero : U.card=0
  · left
    have he : U=∅ := Finset.card_eq_zero.mp hzero
    intro s hs
    apply Finset.sum_eq_zero
    intro i hi
    by_contra! hn
    have hu : i∈U := (hm i).mpr ⟨(Finset.mem_sdiff.mp hi).2,hn⟩
    simpa [he] using hu
  · have hOne : U.card=1 := by omega
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hOne
    have hyU : y∈U := by simp [hy]
    have hy' := (hm y).mp hyU
    right
    refine ⟨y,hy'.1,hy'.2,?_⟩
    intro s hs
    let V := (s \ T)∩{y}
    have hsum : (∑ i∈V,b i) = ∑ i∈s \ T,b i := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi hni
      by_contra! hn
      have hu : i∈U := (hm i).mpr ⟨(Finset.mem_sdiff.mp hi).2,hn⟩
      have hiy : i=y := by simpa [hy] using hu
      exact hni (Finset.mem_inter.mpr ⟨hi,by simp [hiy]⟩)
    rw [← hsum]
    by_cases hsY : y∈s
    · have hV : V={y} := by
        ext i
        simp [V,hy'.1]
        intro he
        subst i
        exact ⟨hsY,hy'.1⟩
      simp [hV,bit,hsY]
    · have hV : V=∅ := by
        ext i
        simp [V]
        intro hi hni he
        subst i
        contradiction
      simp [hV,bit,hsY]

/-- Binary values on a family are pointwise constant, a coordinate bit,
    or its complement. -/
def PointCanonical (F : Finset (Finset α)) (c : ℚ) (b : α→ℚ) : Prop :=
  (∀ s∈F, affVal c b s=0) ∨ (∀ s∈F, affVal c b s=1) ∨
    ∃ i : α, (∀ s∈F, affVal c b s=bit s i) ∨
      (∀ s∈F, affVal c b s=1-bit s i)

theorem constant_pointCanonical (F : Finset (Finset α)) (c C : ℚ) (b : α→ℚ)
    (hB : AffineBinary F c b) (he : ∀ s∈F, affVal c b s=C) :
    PointCanonical F c b := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨s,hs⟩ := h
    have h' := hB s hs
    rw [he s hs] at h'
    rcases h' with h₀|h₁
    · exact Or.inl (fun t ht => (he t ht).trans h₀)
    · exact Or.inr (Or.inl (fun t ht => (he t ht).trans h₁))
  · left
    intro s hs
    exact (h ⟨s,hs⟩).elim

theorem one_bit_pointCanonical (F : Finset (Finset α)) (c C a : ℚ) (b : α→ℚ)
    (i : α) (hB : AffineBinary F c b)
    (he : ∀ s∈F, affVal c b s=C+a*bit s i) :
    PointCanonical F c b := by
  classical
  by_cases h₁ : ∃ s∈F, i∈s
  · by_cases h₀ : ∃ s∈F, i∉s
    · obtain ⟨s,hs,his⟩ := h₁
      obtain ⟨t,ht,hit⟩ := h₀
      have hsB := hB s hs
      have htB := hB t ht
      rw [he s hs,bit_mem his,mul_one] at hsB
      rw [he t ht,bit_notMem hit,mul_zero,add_zero] at htB
      rcases hsB with hsB|hsB <;> rcases htB with htB|htB
      · left
        intro v hv
        rw [he v hv]
        by_cases hi : i∈v <;> simp [bit,hi,htB] at * <;> linarith
      · right; right
        refine ⟨i,Or.inr ?_⟩
        intro v hv
        rw [he v hv]
        by_cases hi : i∈v <;> simp [bit,hi,htB] at * <;> linarith
      · right; right
        refine ⟨i,Or.inl ?_⟩
        intro v hv
        rw [he v hv]
        by_cases hi : i∈v <;> simp [bit,hi,htB] at * <;> linarith
      · right; left
        intro v hv
        rw [he v hv]
        by_cases hi : i∈v <;> simp [bit,hi,htB] at * <;> linarith
    · apply constant_pointCanonical F c (C+a) b hB
      intro s hs
      have hi : i∈s := by
        by_contra! hi
        exact h₀ ⟨s,hs,hi⟩
      simp [he s hs,bit_mem hi]
  · apply constant_pointCanonical F c C b hB
    intro s hs
    have hi : i∉s := fun hi => h₁ ⟨s,hs,hi⟩
    simp [he s hs,bit_notMem hi]

/-- Every binary affine function on a high-density subset of one layer,
    with arbitrary extra free variables, is pointwise a bit or constant. -/
theorem layer_pointCanonical (F : Finset (Finset α)) (T : Finset α)
    (H : ℕ) (c : ℚ) (b : α→ℚ) (hH : 2≤H)
    (hρ : 1<(H:ℚ)*(2*density F)^2)
    (hL : ∀ s∈F, (s∩T).card=H) (hB : AffineBinary F c b) :
    PointCanonical F c b := by
  have hlayer := layer_one_term F T H c b hH hρ hL hB
  have hfree := free_one_term F T H c b hρ hL hB
  rcases hlayer with ⟨C,hC⟩ | ⟨x,hx,C,a,ha,hxEq⟩
  · rcases hfree with hzero | ⟨y,hy,hy₀,hyEq⟩
    · apply constant_pointCanonical F c C b hB
      intro s hs
      rw [hC s hs,hzero s hs,add_zero]
    · apply one_bit_pointCanonical F c C (b y) b y hB
      intro s hs
      rw [hC s hs,hyEq s hs]
  · rcases hfree with hzero | ⟨y,hy,hy₀,hyEq⟩
    · apply one_bit_pointCanonical F c C a b x hB
      intro s hs
      rw [hxEq s hs,hzero s hs,add_zero]
    · exfalso
      have hxy : x≠y := by
        intro h; subst y; exact hy hx
      have hf : ∀ s∈F,
          C+a*bit s x+b y*bit s y=0 ∨ C+a*bit s x+b y*bit s y=1 := by
        intro s hs
        have he := hB s hs
        rwa [hxEq s hs,hyEq s hs] at he
      have hd := layer_free_pair_density_le F T H C a (b y) (by omega) hL
        hf hx hy hxy ha hy₀
      have hρ0 : 0≤2*density F := mul_nonneg (by norm_num) (density_nonneg F)
      have hs := sq_le_rat hρ0 (show 2*density F≤p (H-1)+p H/2 by linarith)
      have hm := mul_le_mul_of_nonneg_left hs (show 0≤(H:ℚ) by positivity)
      have hnum := p_boundary_sq_lt hH
      linarith only [hρ,hm,hnum]

#print axioms free_one_term
#print axioms one_bit_pointCanonical
#print axioms layer_pointCanonical

end Rigidity
end ACZ
