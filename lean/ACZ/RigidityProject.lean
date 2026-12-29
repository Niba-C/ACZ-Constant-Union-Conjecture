import ACZ.RigidityNormalize
import ACZ.WeightedLevel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset
namespace ACZ
namespace Rigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem density_normGraph (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ) :
    density (normGraph E r a) = density E / 2 := by
  unfold density
  rw [normGraph_card, Fintype.card_option, pow_succ]
  have h : (2 : ℚ)^Fintype.card α ≠ 0 := by positivity
  field_simp

def project (F : Finset (Finset α)) (T : Finset α) : Finset (Finset T) :=
  F.image (fun s => s.subtype (· ∈ T))

theorem density_le_project (F : Finset (Finset α)) (T : Finset α) :
    density F ≤ density (project F T) := by
  classical
  let f : Finset α → Finset T × Finset α :=
    fun s => (s.subtype (· ∈ T), s \ T)
  have hf : Function.Injective f := by
    intro s t he
    apply RigidityFiber.trace_split_injective T
    apply Prod.ext
    · have he₁ := congrArg Prod.fst he
      have he₂ := congrArg (fun u : Finset T => u.map (Function.Embedding.subtype (· ∈ T))) he₁
      have hst : s.filter (· ∈ T) = t.filter (· ∈ T) := by
        simpa [f] using he₂
      ext i
      have h' := congrArg (fun u : Finset α => i ∈ u) hst
      simpa using iff_of_eq h'
    · have h' : (f s).2 = (f t).2 := congrArg (fun z : Finset T × Finset α => z.2) he
      exact h'
  have hc : F.card ≤ (project F T).card * 2^((univ : Finset α) \ T).card := by
    have h := Finset.card_le_card_of_injOn
      (t := (project F T) ×ˢ ((univ : Finset α) \ T).powerset) f
      (by
        intro s hs
        apply Finset.mem_product.mpr
        constructor
        · exact Finset.mem_image_of_mem _ hs
        · apply Finset.mem_powerset.mpr
          intro i hi
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩)
      hf.injOn
    simpa using h
  have hd : ((univ : Finset α) \ T).card + T.card = Fintype.card α := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have hq : (F.card : ℚ) ≤ ((project F T).card : ℚ) *
      (2 : ℚ)^((univ : Finset α) \ T).card := by exact_mod_cast hc
  unfold density
  rw [Fintype.card_coe, ← hd, pow_add]
  calc
    _ ≤ (((project F T).card : ℚ) * (2 : ℚ)^((univ : Finset α) \ T).card) /
        ((2 : ℚ)^((univ : Finset α) \ T).card * (2 : ℚ)^T.card) :=
      div_le_div_of_nonneg_right hq (by positivity)
    _ = _ := by
      have h₁ : (2 : ℚ)^((univ : Finset α) \ T).card ≠ 0 := by positivity
      have h₂ : (2 : ℚ)^T.card ≠ 0 := by positivity
      field_simp

theorem project_weight (w : α → ℚ) (T : Finset α)
    (hz : ∀ i, i ∉ T → w i = 0) (s : Finset α) :
    weightSum (fun i : T => w i) (s.subtype (· ∈ T)) = weightSum w s := by
  classical
  unfold weightSum
  calc
    _ = ∑ i ∈ ((s.subtype (· ∈ T)).map (Function.Embedding.subtype (· ∈ T))), w i := by
      rw [Finset.sum_map]
      rfl
    _ = ∑ i ∈ s.filter (· ∈ T), w i := by rw [Finset.subtype_map]
    _ = ∑ i ∈ s, w i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hs hi
      exact hz i (by
        intro ht
        exact hi (Finset.mem_filter.mpr ⟨hs, ht⟩))

theorem project_subset_level {F : Finset (Finset α)} {w : α → ℚ}
    {H : ℚ} (T : Finset α)
    (hz : ∀ i, i ∉ T → w i = 0)
    (hf : ∀ s ∈ F, weightSum w s = H) :
    project F T ⊆ weightedLevel (fun i : T => w i) H := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  exact mem_weightedLevel.mpr ((project_weight w T hz s).trans (hf s hs))

theorem normGraph_subset_level (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ)
    (hf : AffineBinary E r a) :
    normGraph E r a ⊆ weightedLevel (wNorm r a) (normTarget r a) := by
  intro t ht
  exact mem_weightedLevel.mpr (normGraph_weight hf ht)

/-- All nonzero normalized coordinates, on their actual subtype. -/
def supportNorm (r : ℚ) (a : α → ℚ) : Finset (Option α) :=
  Finset.univ.filter (fun i => 0 < wNorm r a i)

@[simp] theorem mem_supportNorm (r : ℚ) (a : α → ℚ) (i : Option α) :
    i ∈ supportNorm r a ↔ 0 < wNorm r a i := by
  simp [supportNorm]

theorem norm_zero_outside (r : ℚ) (a : α → ℚ) (i : Option α)
    (h : i ∉ supportNorm r a) : wNorm r a i = 0 := by
  have h₁ : 0 ≤ wNorm r a i := abs_nonneg _
  have h₂ : ¬0 < wNorm r a i := by simpa using h
  linarith

theorem norm_weight_le_one (r : ℚ) (a : α → ℚ)
    (ha : ∀ i, |a i| ≤ 1) (i : Option α) : wNorm r a i ≤ 1 := by
  cases i with
  | none => rw [wNorm_none]
  | some i => rw [wNorm_some]; exact ha i

theorem density_norm_le_level (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ)
    (hf : AffineBinary E r a) :
    density E / 2 ≤ density (weightedLevel
      (fun i : supportNorm r a => wNorm r a i) (normTarget r a)) := by
  rw [← density_normGraph E r a]
  exact (density_le_project (normGraph E r a) (supportNorm r a)).trans
    (density_mono (project_subset_level _ (norm_zero_outside r a)
      (fun t ht => normGraph_weight hf ht)))

/-- A genuinely nonunit coefficient restricts at most one state in its own bit fiber. -/
theorem density_le_half_of_nonunit (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ)
    (hf : AffineBinary E r a) (i : α)
    (hne0 : a i ≠ 0) (hne1 : a i ≠ 1) (hneN : a i ≠ -1) :
    density E ≤ 1/2 := by
  classical
  have hi : i ∈ (Finset.univ : Finset α) := by simp
  let f : Finset α → Finset α := fun s => s.erase i
  have hinj : Set.InjOn f (E : Set (Finset α)) := by
    intro s hs t ht he
    by_cases his : i ∈ s <;> by_cases hit : i ∈ t
    · have hs' := Finset.insert_erase his
      have ht' := Finset.insert_erase hit
      exact hs'.symm.trans ((congrArg (insert i) he).trans ht')
    · have hsum := Finset.sum_erase_add _ a his
      have hte : t.erase i = t := Finset.erase_eq_of_notMem hit
      have hh : s.erase i = t := he.trans hte
      rw [hh] at hsum
      have hsB := hf s hs
      have htB := hf t ht
      unfold affVal at hsB htB
      rcases hsB with hsB | hsB <;> rcases htB with htB | htB <;> exfalso
      · exact hne0 (by linarith)
      · exact hneN (by linarith)
      · exact hne1 (by linarith)
      · exact hne0 (by linarith)
    · have hsum := Finset.sum_erase_add _ a hit
      have hse : s.erase i = s := Finset.erase_eq_of_notMem his
      have hh : t.erase i = s := he.symm.trans hse
      rw [hh] at hsum
      have hsB := hf s hs
      have htB := hf t ht
      unfold affVal at hsB htB
      rcases hsB with hsB | hsB <;> rcases htB with htB | htB <;> exfalso
      · exact hne0 (by linarith)
      · exact hne1 (by linarith)
      · exact hneN (by linarith)
      · exact hne0 (by linarith)
    · simpa [f, Finset.erase_eq_of_notMem his, Finset.erase_eq_of_notMem hit] using he
  have hc : E.card ≤ 2^((Finset.univ : Finset α).erase i).card := by
    have h := Finset.card_le_card_of_injOn
      (t := ((Finset.univ : Finset α).erase i).powerset) f
      (by
        intro s hs
        apply Finset.mem_powerset.mpr
        intro j hj
        simpa [f] using (Finset.mem_erase.mp hj).1) hinj
    simpa using h
  have hd : ((Finset.univ : Finset α).erase i).card + 1 = Fintype.card α := by
    rw [Finset.card_erase_of_mem hi, Finset.card_univ]
    have hp : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  unfold density
  rw [← hd, pow_succ]
  apply (div_le_iff₀ (by positivity)).mpr
  have hq : (E.card : ℚ) ≤ (2 : ℚ)^((Finset.univ : Finset α).erase i).card := by
    exact_mod_cast hc
  linarith

#print axioms density_le_project
#print axioms density_norm_le_level
#print axioms density_le_half_of_nonunit

end Rigidity
end ACZ
