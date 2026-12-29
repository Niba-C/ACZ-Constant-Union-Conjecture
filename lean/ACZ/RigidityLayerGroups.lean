import ACZ.RigidityLayerPair

open Finset
namespace ACZ
namespace Rigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If all coefficients on T are m or m+1, the binary output depends on the chosen
    number from the larger-coefficient group, plus the fixed free trace. -/
theorem eval_layer_groups (c m : ℚ) (b : α → ℚ) (s T G : Finset α) (H : ℕ)
    (hG : G ⊆ T) (hL : (s ∩ T).card = H)
    (hb : ∀ i ∈ T, b i = m + if i ∈ G then 1 else 0) :
    affVal c b s = c + m * (H : ℚ) +
      ((s ∩ G).card : ℚ) + ∑ i ∈ s \ T, b i := by
  rw [affVal_split c b s T]
  have hs : (∑ i ∈ s ∩ T, b i) = m * (H : ℚ) + ((s ∩ G).card : ℚ) := by
    calc
      _ = ∑ i ∈ s ∩ T, (m + if i ∈ G then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl (fun i hi => hb i (Finset.mem_inter.mp hi).2)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hfilter : (s ∩ T).filter (· ∈ G) = s ∩ G := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · tauto
          · intro h
            exact ⟨⟨h.1, hG h.2⟩, h.2⟩
        rw [← Finset.sum_filter, hfilter]
        simp [hL, nsmul_eq_mul, mul_comm]
  rw [hs]
  unfold affVal
  ring

/-- On any fixed trace outside T, admissible counts in G differ by at most one. -/
theorem layer_counts_close (F : Finset (Finset α)) (T G : Finset α)
    (H : ℕ) (c m : ℚ) (b : α → ℚ) (hG : G ⊆ T)
    (hL : ∀ s ∈ F, (s ∩ T).card = H) (hB : AffineBinary F c b)
    (hb : ∀ i ∈ T, b i = m + if i ∈ G then 1 else 0)
    {s t : Finset α} (hs : s ∈ F) (ht : t ∈ F) (he : s \ T = t \ T) :
    (s ∩ G).card ≤ (t ∩ G).card + 1 := by
  have h₁ := eval_layer_groups c m b s T G H hG (hL s hs) hb
  have h₂ := eval_layer_groups c m b t T G H hG (hL t ht) hb
  rw [he] at h₁
  have hBs := hB s hs
  have hBt := hB t ht
  have hq : ((s ∩ G).card : ℚ) ≤ ((t ∩ G).card : ℚ) + 1 := by
    rcases hBs with hBs | hBs <;> rcases hBt with hBt | hBt <;> linarith
  exact_mod_cast hq

def groupFiber (F : Finset (Finset α)) (T u G : Finset α) (i : ℕ) :
    Finset (Finset α) :=
  (RigidityFiber.fiber F ((univ : Finset α) \ T) u).filter (fun s => (s ∩ G).card = i)

theorem sdiff_free_eq_inter (s T : Finset α) :
    s \ ((univ : Finset α) \ T) = s ∩ T := by
  ext i
  simp

theorem trace_free_eq_sdiff (s T : Finset α) :
    s ∩ ((univ : Finset α) \ T) = s \ T := by
  ext i
  simp

theorem card_groupFiber_le (F : Finset (Finset α)) (T u G : Finset α)
    (H i : ℕ) (hi : i ≤ H) (hG : G ⊆ T)
    (hL : ∀ s ∈ F, (s ∩ T).card = H) :
    (groupFiber F T u G i).card ≤
      Nat.choose G.card i * Nat.choose (T \ G).card (H-i) := by
  classical
  let C := (univ : Finset α) \ T
  let F' := groupFiber F T u G i
  have hf : ∀ s ∈ F', s ∈ RigidityFiber.fiber F C u ∧ (s ∩ G).card = i := by
    intro s hs
    exact Finset.mem_filter.mp hs
  have htrace : ∀ s ∈ F', s ∩ C = u := fun s hs =>
    (RigidityFiber.mem_fiber.mp (hf s hs).1).2
  have hinj : Set.InjOn (fun s : Finset α => s \ C) (F' : Set (Finset α)) := by
    intro s hs t ht he
    exact RigidityFiber.trace_split_injective C
      (Prod.ext ((htrace s hs).trans (htrace t ht).symm) he)
  let P := F'.image (fun s => s \ C)
  have hc : P.card = F'.card := Finset.card_image_of_injOn hinj
  rw [← hc]
  apply RigidityFiber.card_two_ranks_le
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    change t \ ((univ : Finset α) \ T) ⊆ T
    rw [sdiff_free_eq_inter]
    exact Finset.inter_subset_right
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    change ((t \ ((univ : Finset α) \ T)) ∩ G).card = i
    rw [sdiff_free_eq_inter]
    have h : (t ∩ T) ∩ G = t ∩ G := by
      ext z
      simp only [Finset.mem_inter]
      constructor
      · tauto
      · intro hz
        exact ⟨⟨hz.1, hG hz.2⟩, hz.2⟩
    rw [h]
    exact (hf t ht).2
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    change ((t \ ((univ : Finset α) \ T)) \ G).card = H-i
    rw [sdiff_free_eq_inter, Finset.card_sdiff]
    have he : G ∩ (t ∩ T) = t ∩ G := by
      ext z
      simp only [Finset.mem_inter]
      constructor
      · tauto
      · intro hz
        exact ⟨hz.2, hz.1, hG hz.2⟩
    rw [he, hL t (RigidityFiber.mem_fiber.mp (hf t ht).1).1, (hf t ht).2]

/-- Each fixed outside trace has at most two adjacent group counts. -/
theorem layer_fiber_count (F : Finset (Finset α)) (T G : Finset α)
    (H : ℕ) (c m : ℚ) (b : α → ℚ) (hH : 2 ≤ H) (hG : G ⊆ T)
    (hL : ∀ s ∈ F, (s ∩ T).card = H) (hB : AffineBinary F c b)
    (hb : ∀ i ∈ T, b i = m + if i ∈ G then 1 else 0)
    (u : Finset α) :
    ∃ i j : ℕ, i+j+1=H ∧
      (RigidityFiber.fiber F ((univ : Finset α) \ T) u).card ≤
        Nat.choose G.card i * Nat.choose (T \ G).card (j+1) +
        Nat.choose G.card (i+1) * Nat.choose (T \ G).card j := by
  classical
  let C := (univ : Finset α) \ T
  let V := RigidityFiber.fiber F C u
  by_cases hV : V.Nonempty
  · let S := V.image (fun s => (s ∩ G).card)
    have hS : S.Nonempty := hV.image _
    let k := S.min' hS
    obtain ⟨v, hv, hvk⟩ : ∃ v ∈ V, (v ∩ G).card = k :=
      Finset.mem_image.mp (Finset.min'_mem S hS)
    have hkH : k ≤ H := by
      rw [← hvk, ← hL v (RigidityFiber.mem_fiber.mp hv).1]
      apply Finset.card_le_card
      intro z hz
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hz).1, hG (Finset.mem_inter.mp hz).2⟩
    have hclose : ∀ s ∈ V, k ≤ (s ∩ G).card ∧ (s ∩ G).card ≤ k+1 := by
      intro s hs
      refine ⟨Finset.min'_le S _ (Finset.mem_image_of_mem _ hs), ?_⟩
      rw [← hvk]
      apply layer_counts_close F T G H c m b hG hL hB hb
        (RigidityFiber.mem_fiber.mp hs).1 (RigidityFiber.mem_fiber.mp hv).1
      rw [← trace_free_eq_sdiff s T, ← trace_free_eq_sdiff v T]
      exact (RigidityFiber.mem_fiber.mp hs).2.trans (RigidityFiber.mem_fiber.mp hv).2.symm
    let i := min k (H-1)
    let j := H-i-1
    have hi : i < H := by
      dsimp [i]
      omega
    have hij : i+j+1=H := by
      dsimp [j]
      omega
    have hall : ∀ s∈V, (s ∩ G).card = i ∨ (s ∩ G).card = i+1 := by
      intro s hs
      have hmax : (s ∩ G).card ≤ H := by
        rw [← hL s (RigidityFiber.mem_fiber.mp hs).1]
        apply Finset.card_le_card
        intro z hz
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hz).1, hG (Finset.mem_inter.mp hz).2⟩
      have hh := hclose s hs
      dsimp [i]
      omega
    have hc : V.card ≤ (groupFiber F T u G i).card +
        (groupFiber F T u G (i+1)).card := by
      have hsub : V ⊆ groupFiber F T u G i ∪ groupFiber F T u G (i+1) := by
        intro s hs
        rcases hall s hs with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hs,h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hs,h⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h₁ := card_groupFiber_le F T u G H i (by omega) hG hL
    have h₂ := card_groupFiber_le F T u G H (i+1) (by omega) hG hL
    have he₁ : H-i = j+1 := by omega
    have he₂ : H-(i+1)=j := by omega
    rw [he₁] at h₁
    rw [he₂] at h₂
    exact ⟨i,j,hij,hc.trans (Nat.add_le_add h₁ h₂)⟩
  · refine ⟨0,H-1,by omega,?_⟩
    have he : V=∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    change V.card ≤ _
    rw [he]
    simp

#print axioms eval_layer_groups
#print axioms layer_fiber_count

end Rigidity
end ACZ
