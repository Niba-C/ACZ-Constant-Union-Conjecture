import ACZ.RigidityProject

open Finset
namespace ACZ
namespace Rigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem affVal_split (c : ℚ) (b : α → ℚ) (s Q : Finset α) :
    affVal c b s = affVal c b (s \ Q) + ∑ i ∈ s ∩ Q, b i := by
  unfold affVal
  have hs := Finset.sum_sdiff (f := b) (Finset.inter_subset_left : s ∩ Q ⊆ s)
  have he : s \ (s ∩ Q) = s \ Q := by ext i; simp
  rw [he] at hs
  linarith

theorem pair_trace_cases (s : Finset α) (x y : α) (hxy : x ≠ y) :
    s ∩ {x,y} = ∅ ∨ s ∩ {x,y} = {x} ∨
      s ∩ {x,y} = {y} ∨ s ∩ {x,y} = {x,y} := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · right; right; right
    ext i
    by_cases hix : i = x
    · subst i; simp [hx]
    · by_cases hiy : i = y
      · subst i; simp [hy]
      · simp [hix, hiy]
  · right; left
    ext i
    by_cases hix : i = x
    · subst i; simp [hx]
    · by_cases hiy : i = y
      · subst i; simp [hy, hxy.symm]
      · simp [hix, hiy]
  · right; right; left
    ext i
    by_cases hix : i = x
    · subst i; simp [hx, hxy]
    · by_cases hiy : i = y
      · subst i; simp [hy]
      · simp [hix, hiy]
  · left
    ext i
    by_cases hix : i = x
    · subst i; simp [hx]
    · by_cases hiy : i = y
      · subst i; simp [hy]
      · simp [hix, hiy]

theorem card_layer_split (s T Q : Finset α) (hQ : Q ⊆ T) :
    (s ∩ T).card = ((s \ Q) ∩ (T \ Q)).card + (s ∩ Q).card := by
  have h₁ : (s ∩ T) \ Q = (s \ Q) ∩ (T \ Q) := by
    ext i; simp; tauto
  have h₂ : (s ∩ T) ∩ Q = s ∩ Q := by
    ext i
    simp only [Finset.mem_inter]
    constructor
    · tauto
    · intro h
      exact ⟨⟨h.1, hQ h.2⟩, h.2⟩
  rw [← h₁, ← h₂, Finset.card_sdiff_add_card_inter]

/-- Forbidden coefficient difference makes the projection deleting two layer bits injective. -/
theorem layer_pair_inj (F : Finset (Finset α)) (T : Finset α) (H : ℕ)
    (c : ℚ) (b : α → ℚ)
    (hl : ∀ s ∈ F, (s ∩ T).card = H) (hb : AffineBinary F c b)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hd0 : b x - b y ≠ 0) (hd1 : b x - b y ≠ 1) (hdN : b x - b y ≠ -1) :
    Set.InjOn (fun s : Finset α => s \ {x,y}) (F : Set (Finset α)) := by
  classical
  intro s hs t ht he
  let Q : Finset α := {x,y}
  have hQ : Q ⊆ T := by
    intro z hz
    simp [Q] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hs₁ := card_layer_split s T Q hQ
  have ht₁ := card_layer_split t T Q hQ
  rw [hl s hs] at hs₁
  rw [hl t ht] at ht₁
  change s \ Q = t \ Q at he
  rw [he] at hs₁
  have hc : (s ∩ Q).card = (t ∩ Q).card := by omega
  have hs₂ := affVal_split c b s Q
  have ht₂ := affVal_split c b t Q
  rw [he] at hs₂
  have htr : s ∩ Q = t ∩ Q := by
    dsimp [Q] at hc hs₂ ht₂ ⊢
    have hp : ({x,y} : Finset α).card = 2 := by simp [hxy]
    rcases pair_trace_cases s x y hxy with hS | hS | hS | hS <;>
      rcases pair_trace_cases t x y hxy with hT | hT | hT | hT <;>
      first
      | exact hS.trans hT.symm
      | exfalso
        simp only [hS,hT, Finset.card_empty, Finset.card_singleton, hp] at hc <;> omega
      | exfalso
        rw [hS] at hs₂
        rw [hT] at ht₂
        simp at hs₂ ht₂
        have hbS := hb s hs
        have hbT := hb t ht
        rcases hbS with hS' | hS' <;> rcases hbT with hT' | hT' <;>
          first
          | exact hd0 (by linarith)
          | exact hd1 (by linarith)
          | exact hdN (by linarith)
  exact RigidityFiber.trace_split_injective Q (Prod.ext htr he)

/-- Direct bound by one state of the two selected bits. -/
theorem layer_pair_small (F : Finset (Finset α)) (T : Finset α) (H : ℕ)
    (c : ℚ) (b : α → ℚ)
    (hl : ∀ s ∈ F, (s ∩ T).card = H) (hb : AffineBinary F c b)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hd0 : b x - b y ≠ 0) (hd1 : b x - b y ≠ 1) (hdN : b x - b y ≠ -1) :
    density F ≤ 1 / 4 := by
  classical
  let Q : Finset α := {x,y}
  have hi := layer_pair_inj F T H c b hl hb hx hy hxy hd0 hd1 hdN
  have hc : F.card ≤ 2^((univ : Finset α) \ Q).card := by
    have h := Finset.card_le_card_of_injOn
      (t := ((univ : Finset α) \ Q).powerset) (fun s : Finset α => s \ Q)
      (by
        intro s hs
        apply Finset.mem_powerset.mpr
        intro z hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩)
      hi
    simpa using h
  have hd : ((univ : Finset α) \ Q).card + 2 = Fintype.card α := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
    have hQ : Q.card = 2 := by simp [Q, hxy]
    simpa [hQ] using h
  unfold density
  rw [← hd, pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  have hq : (F.card : ℚ) ≤ (2 : ℚ)^((univ : Finset α) \ Q).card := by exact_mod_cast hc
  norm_num
  linarith

/-- Refined three-layer estimate after deleting the two selected bits. -/
theorem layer_pair_refined (F : Finset (Finset α)) (T : Finset α) (H : ℕ)
    (c : ℚ) (b : α → ℚ)
    (hH : 2 ≤ H) (hl : ∀ s ∈ F, (s ∩ T).card = H)
    (hb : AffineBinary F c b)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hd0 : b x - b y ≠ 0) (hd1 : b x - b y ≠ 1) (hdN : b x - b y ≠ -1) :
    density F ≤ (p H + p (H-1) + p (H-2)) / 4 := by
  classical
  let Q : Finset α := {x,y}
  let D := T \ Q
  let W := (univ : Finset α) \ T
  let G := F.image (fun s => s \ Q)
  let P := (D.powersetCard H ∪ D.powersetCard (H-1)) ∪ D.powersetCard (H-2)
  have hQ : Q ⊆ T := by
    intro z hz
    simp [Q] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hi := layer_pair_inj F T H c b hl hb hx hy hxy hd0 hd1 hdN
  have hGc : G.card = F.card := Finset.card_image_of_injOn hi
  have hP : ∀ s ∈ G, s ∩ D ∈ P := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have hc := card_layer_split t T Q hQ
    rw [hl t ht] at hc
    change H = ((t \ Q) ∩ D).card + (t ∩ Q).card at hc
    have hsub : (t \ Q) ∩ D ⊆ D := Finset.inter_subset_right
    rcases pair_trace_cases t x y hxy with h₀ | h₁ | h₂ | h₃
    · change t ∩ Q = ∅ at h₀
      rw [h₀, Finset.card_empty, Nat.add_zero] at hc
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_powersetCard.mpr ⟨hsub, hc.symm⟩))))
    · change t ∩ Q = {x} at h₁
      rw [h₁, Finset.card_singleton] at hc
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_powersetCard.mpr ⟨hsub, by omega⟩))))
    · change t ∩ Q = {y} at h₂
      rw [h₂, Finset.card_singleton] at hc
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_powersetCard.mpr ⟨hsub, by omega⟩))))
    · change t ∩ Q = {x,y} at h₃
      have hq : ({x,y} : Finset α).card = 2 := by simp [hxy]
      rw [h₃, hq] at hc
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_powersetCard.mpr ⟨hsub, by omega⟩))
  have hW : ∀ s ∈ G, s \ D ∈ W.powerset := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    apply Finset.mem_powerset.mpr
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, D, W] at hz ⊢
    tauto
  have hc := RigidityFiber.card_le_split G P W.powerset D hP hW
  have hPc : P.card ≤ Nat.choose D.card H + Nat.choose D.card (H-1) +
      Nat.choose D.card (H-2) := by
    calc
      P.card ≤ (D.powersetCard H ∪ D.powersetCard (H-1)).card +
          (D.powersetCard (H-2)).card := Finset.card_union_le _ _
      _ ≤ (D.powersetCard H).card + (D.powersetCard (H-1)).card +
          (D.powersetCard (H-2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = _ := by simp
  have hF : (F.card : ℚ) ≤
      ((Nat.choose D.card H : ℚ) + Nat.choose D.card (H-1) + Nat.choose D.card (H-2)) *
        (2 : ℚ)^W.card := by
    rw [hGc, Finset.card_powerset] at hc
    exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hPc)
  have hd : D.card + W.card + 2 = Fintype.card α := by
    have h₁ := Finset.card_sdiff_add_card_eq_card hQ
    have h₂ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    have hQc : Q.card = 2 := by simp [Q, hxy]
    change D.card + Q.card = T.card at h₁
    change W.card + T.card = (Finset.univ : Finset α).card at h₂
    rw [Finset.card_univ] at h₂
    omega
  have hB : (Nat.choose D.card H : ℚ) + Nat.choose D.card (H-1) + Nat.choose D.card (H-2) ≤
      (p H + p (H-1) + p (H-2)) * (2 : ℚ)^D.card := by
    have h₀ := (div_le_iff₀ (by positivity :
      0 < (2 : ℚ)^D.card)).mp (binomProb_le_p D.card H)
    have h₁ := (div_le_iff₀ (by positivity :
      0 < (2 : ℚ)^D.card)).mp (binomProb_le_p D.card (H-1))
    have h₂ := (div_le_iff₀ (by positivity :
      0 < (2 : ℚ)^D.card)).mp (binomProb_le_p D.card (H-2))
    unfold binomProb at h₀ h₁ h₂
    linarith
  unfold density
  rw [← hd, pow_add, pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (2:ℚ)^W.card)
  calc
    _ ≤ _ := hF.trans hm
    _ = _ := by ring

#print axioms layer_pair_inj
#print axioms layer_pair_small
#print axioms layer_pair_refined

end Rigidity
end ACZ
