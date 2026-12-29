import ACZ.RigidityLayerCanonical

open Finset
namespace ACZ
namespace Rigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

def unitCoef (i : α) (j : α) : ℚ := if j=i then 1 else 0

theorem affVal_unitCoef (s : Finset α) (i : α) :
    affVal 0 (unitCoef i) s = bit s i := by
  classical
  unfold affVal unitCoef bit
  simp

theorem affVal_const (u : ℚ) (s : Finset α) :
    affVal u (0 : α→ℚ) s = u := by
  simp [affVal]

theorem affVal_compl (u : ℚ) (b : α→ℚ) (s : Finset α) :
    affVal (1-u) (fun i => -b i) s = 1-affVal u b s := by
  unfold affVal
  rw [Finset.sum_neg_distrib]
  ring

theorem affine_identity_of_equal {E : Finset (Finset α)}
    (hspan : AffineSpans E) {u v : ℚ} {a b : α→ℚ}
    (h : ∀ s∈E, affVal u a s = affVal v b s) :
    u=v ∧ a=b := by
  have he : ∀ s∈E, affVal (u-v) (fun i => a i-b i) s=0 := by
    intro s hs
    have h' := h s hs
    unfold affVal at h' ⊢
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨h₁,h₂⟩ := hspan (u-v) (fun i => a i-b i) he
  refine ⟨sub_eq_zero.mp h₁,?_⟩
  funext i
  have h' := congrFun h₂ i
  change a i-b i=0 at h'
  exact sub_eq_zero.mp h'

theorem normGraph_layer (E : Finset (Finset α)) (r : ℚ) (a : α→ℚ)
    (ha : ∀ i, |a i| ≤ 1) (hr : 1 < |r|)
    (hρ : 1 < |r| * density E^2) (hf : AffineBinary E r a) :
    ∃ H : ℕ, 2≤H ∧
      1<(H:ℚ)*(2*density (normGraph E r a))^2 ∧
      ∀ t∈normGraph E r a, (t∩supportNorm r a).card=H := by
  classical
  have hunit := normalized_weights_unit E r a ha hr hρ hf
  have hw : ∀ i : Option α,
      wNorm r a i = if i∈supportNorm r a then 1 else 0 := by
    intro i
    rcases hunit i with h | h
    · have hn : i∉supportNorm r a := by simp [mem_supportNorm,h]
      simp [h,hn]
    · have hi : i∈supportNorm r a := by simp [mem_supportNorm,h]
      simp [h,hi]
  have hsum : ∀ t : Finset (Option α),
      ∑ i∈t,wNorm r a i = ((t∩supportNorm r a).card:ℚ) := by
    intro t
    calc
      _ = ∑ i∈t, if i∈supportNorm r a then (1:ℚ) else 0 :=
        Finset.sum_congr rfl (fun i hi => hw i)
      _ = ∑ i∈t.filter (·∈supportNorm r a), (1:ℚ) := by rw [Finset.sum_filter]
      _ = _ := by
        have he : t.filter (fun i => 0 < wNorm r a i)=t∩supportNorm r a := by ext; simp
        simp [he,nsmul_eq_mul]
  have hE : E.Nonempty := by
    by_contra! h
    subst E
    simp [density] at hρ
    norm_num at hρ
  obtain ⟨s,hs⟩ := hE
  let H := ((normExtend r a s)∩supportNorm r a).card
  have ht : normExtend r a s ∈ normGraph E r a := Finset.mem_image_of_mem _ hs
  have hHs := normGraph_weight hf ht
  rw [hsum] at hHs
  change (H:ℚ)=normTarget r a at hHs
  have hK : |r| ≤ (H:ℚ) := (normTarget_ge r a).trans hHs.symm.le
  have hHq : (1:ℚ)<H := hr.trans_le hK
  have hHnat : 2≤H := by
    have h : 1<H := by exact_mod_cast hHq
    omega
  refine ⟨H,hHnat,?_,?_⟩
  · rw [density_normGraph]
    have hm := mul_le_mul_of_nonneg_right hK (sq_nonneg (density E))
    nlinarith only [hρ,hm]
  · intro t ht
    have h := normGraph_weight hf ht
    rw [hsum,← hHs] at h
    exact_mod_cast h

def origBitForm (r : ℚ) (a : α→ℚ) (i : Option α) : ℚ × (α→ℚ) :=
  match i with
  | none => (r,a)
  | some i => (0,unitCoef i)

def toggleForm (v : ℚ × (α→ℚ)) (flip : Bool) : ℚ × (α→ℚ) :=
  if flip then (1-v.1, fun i=> -v.2 i) else v

def normalizedBitForm (r : ℚ) (a : α→ℚ) (i : Option α) : ℚ × (α→ℚ) :=
  toggleForm (origBitForm r a i) (decide (i∈negSet r a))

theorem origBitForm_eval {r : ℚ} {a : α→ℚ} {s : Finset α}
    (hf : affVal r a s=0 ∨ affVal r a s=1) (i : Option α) :
    affVal (origBitForm r a i).1 (origBitForm r a i).2 s =
      bit (extend r a s) i := by
  cases i with
  | none => exact (extend_bit_none hf).symm
  | some i =>
    change affVal 0 (unitCoef i) s=bit (extend r a s) (some i)
    rw [affVal_unitCoef]
    simp [bit]

theorem normBitForm_eval {r : ℚ} {a : α→ℚ} {s : Finset α}
    (hf : affVal r a s=0 ∨ affVal r a s=1) (i : Option α) :
    affVal (normalizedBitForm r a i).1 (normalizedBitForm r a i).2 s =
      bit (normExtend r a s) i := by
  rw [normExtend,bit_flip]
  by_cases hi : i∈negSet r a
  · unfold normalizedBitForm toggleForm
    simp only [hi, decide_true, Bool.true_eq, if_true]
    rw [affVal_compl,origBitForm_eval hf]
  · unfold normalizedBitForm toggleForm
    simp only [hi, decide_false, Bool.false_eq_true, if_false]
    exact origBitForm_eval hf i

/-- Global affine identities, not just pointwise evaluation. -/
def CanonicalForm (r : ℚ) (a : α→ℚ) (u : ℚ) (b : α→ℚ) : Prop :=
  (u=0 ∧ b=0) ∨ (u=1 ∧ b=0) ∨
    (∃ i : α, u=0 ∧ b=unitCoef i) ∨
    (∃ i : α, u=1 ∧ b=fun j=> -unitCoef i j) ∨
    (u=r ∧ b=a) ∨ (u=1-r ∧ b=fun i=> -a i)

theorem normalizedBitForm_canonical (r : ℚ) (a : α→ℚ) (i : Option α) :
    CanonicalForm r a (normalizedBitForm r a i).1 (normalizedBitForm r a i).2 := by
  unfold normalizedBitForm toggleForm
  cases i with
  | none =>
    by_cases h : (none : Option α)∈negSet r a
    · simp only [h, decide_true, Bool.true_eq, if_true, origBitForm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
    · simp only [h, decide_false, Bool.false_eq_true, if_false, origBitForm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  | some i =>
    by_cases h : some i∈negSet r a
    · simp only [h, decide_true, Bool.true_eq, if_true, origBitForm]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,by ring,rfl⟩)))
    · simp only [h, decide_false, Bool.false_eq_true, if_false, origBitForm]
      exact Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl⟩))

theorem canonical_compl {r u : ℚ} {a b : α→ℚ}
    (h : CanonicalForm r a u b) :
    CanonicalForm r a (1-u) (fun i => -b i) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨by ring,by funext i; simp⟩)
  · exact Or.inl ⟨by ring,by funext i; simp⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,by ring,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨i,by ring,by funext j; simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring,by funext i; simp⟩))))

/-- Exact critical rigidity theorem on a genuine affine cube subset. -/
theorem affine_binary_canonical (E : Finset (Finset α)) (r : ℚ) (a : α→ℚ)
    (ha : ∀ i, |a i| ≤ 1) (hr : 1 < |r|)
    (hρ : 1 < |r| * density E^2) (hf : AffineBinary E r a)
    (hspan : AffineSpans E) (u : ℚ) (b : α→ℚ)
    (hb : AffineBinary E u b) : CanonicalForm r a u b := by
  classical
  obtain ⟨H,hH,hρH,hL⟩ := normGraph_layer E r a ha hr hρ hf
  let F := normGraph E r a
  let c := liftConst r u a b
  let d := liftCoef r a b
  have hB : AffineBinary F c d := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    have he := hb s hs
    rwa [← lift_eval r u a b s] at he
  have hcanonical := layer_pointCanonical F (supportNorm r a) H c d hH hρH hL hB
  rcases hcanonical with h₀|h₁|⟨i,hi|hi⟩
  · have he : ∀s∈E, affVal u b s=0 := by
      intro s hs
      rw [← lift_eval r u a b s]
      exact h₀ _ (Finset.mem_image_of_mem _ hs)
    exact Or.inl (hspan u b he)
  · have he : ∀s∈E, affVal u b s=affVal 1 (0:α→ℚ) s := by
      intro s hs
      rw [← lift_eval r u a b s,affVal_const]
      exact h₁ _ (Finset.mem_image_of_mem _ hs)
    exact Or.inr (Or.inl (affine_identity_of_equal hspan he))
  · let v := normalizedBitForm r a i
    have he : ∀s∈E, affVal u b s=affVal v.1 v.2 s := by
      intro s hs
      rw [← lift_eval r u a b s]
      exact (hi _ (Finset.mem_image_of_mem _ hs)).trans (normBitForm_eval (hf s hs) i).symm
    obtain ⟨hu,hb'⟩ := affine_identity_of_equal hspan he
    rw [hu,hb']
    exact normalizedBitForm_canonical r a i
  · let v := normalizedBitForm r a i
    have he : ∀s∈E, affVal u b s=affVal (1-v.1) (fun j=> -v.2 j) s := by
      intro s hs
      rw [← lift_eval r u a b s,affVal_compl]
      have h := hi _ (Finset.mem_image_of_mem _ hs)
      rw [← normBitForm_eval (hf s hs) i] at h
      exact h
    obtain ⟨hu,hb'⟩ := affine_identity_of_equal hspan he
    rw [hu,hb']
    exact canonical_compl (normalizedBitForm_canonical r a i)

theorem affine_rigidity (E : Finset (Finset α)) (r : ℚ) (a : α→ℚ)
    (ha : ∀ i, |a i| ≤ 1) (hr : 1 < |r|)
    (hρ : 1 < |r| * density E^2) (hf : AffineBinary E r a)
    (hspan : AffineSpans E) :
    (∀ i, a i=0∨a i=1∨a i= -1) ∧
      ∀ u b, AffineBinary E u b → CanonicalForm r a u b :=
  ⟨affine_coefficients_unit E r a ha hr hρ hf,
    fun u b hb => affine_binary_canonical E r a ha hr hρ hf hspan u b hb⟩

/-- The precise rigidity corollary used in the cross-intersection mixed-term contradiction. -/
theorem rigid_intercept (E : Finset (Finset α)) (r : ℚ) (a : α→ℚ)
    (ha : ∀ i, |a i| ≤ 1) (hr : 1 < |r|)
    (hρ : 1 < |r| * density E^2) (hf : AffineBinary E r a)
    (hspan : AffineSpans E) (u : ℚ) (b : α→ℚ)
    (hb : AffineBinary E u b) (hu : u=r∨u= -r) :
    u=r ∧ b=a := by
  have hcan := affine_binary_canonical E r a ha hr hρ hf hspan u b hb
  have hu0 : u≠0 := by
    intro h
    have hz : r=0 := by rcases hu with hu|hu <;> linarith
    norm_num [hz] at hr
  have hu1 : u≠1 := by
    intro h
    rcases hu with hu|hu
    · have hz : r=1 := by linarith
      simp [hz] at hr
    · have hz : r= -1 := by linarith
      simp [hz] at hr
  have huC : u≠1-r := by
    intro h
    rcases hu with hu|hu
    · have hz : r=1/2 := by linarith
      rw [hz] at hr
      norm_num at hr
    · linarith
  rcases hcan with ⟨h₀,hb'⟩ | ⟨h₁,hb'⟩ | ⟨i,h₀,hb'⟩ | ⟨i,h₁,hb'⟩ |
    ⟨hr',hb'⟩ | ⟨hr',hb'⟩
  · exact (hu0 h₀).elim
  · exact (hu1 h₁).elim
  · exact (hu0 h₀).elim
  · exact (hu1 h₁).elim
  · exact ⟨hr',hb'⟩
  · exact (huC hr').elim

#print axioms normGraph_layer
#print axioms affine_binary_canonical
#print axioms affine_rigidity
#print axioms rigid_intercept

end Rigidity
end ACZ
