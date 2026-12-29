import ACZ.Binomial
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace ACZ

section
variable {α : Type*} [Fintype α]

/-- Actual density in the Boolean cube on the specified finite ground type. -/
def density (F : Finset (Finset α)) : ℚ :=
  (F.card : ℚ) / 2^(Fintype.card α)

theorem density_nonneg (F : Finset (Finset α)) : 0≤density F := by
  unfold density
  positivity

theorem density_mono {F G : Finset (Finset α)} (h : F⊆G) : density F≤density G := by
  unfold density
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card h))
    (by positivity)

/-- Rank-truncated LYM: use actual family, not a prescribed layer count. -/
theorem antichain_density_le_p (F : Finset (Finset α)) {R : ℕ}
    (hanti : IsAntichain (fun s t : Finset α => s⊆t) (↑F : Set (Finset α)))
    (hcard : ∀ s∈F, R≤s.card) : density F ≤ p R := by
  classical
  have hl := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose
    (𝕜:=ℚ) hanti
  have hbound : ∀ s∈F, (1:ℚ)/2^(Fintype.card α) ≤
      p R * ((Fintype.card α).choose s.card : ℚ)⁻¹ := by
    intro s hs
    have hc : 0<((Fintype.card α).choose s.card : ℚ) :=
      by exact_mod_cast (Nat.choose_pos (Finset.card_le_univ s))
    have hh := (binomProb_le_p (Fintype.card α) s.card).trans
      (p_antitone (hcard s hs))
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hc).2
    simpa only [binomProb, div_eq_mul_inv, one_mul, mul_comm] using hh
  calc
    density F = ∑ s ∈ F, (1:ℚ)/2^(Fintype.card α) := by
      simp [density, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ s ∈ F, p R*((Fintype.card α).choose s.card:ℚ)⁻¹ :=
      Finset.sum_le_sum hbound
    _ = p R*(∑ s ∈ F, ((Fintype.card α).choose s.card:ℚ)⁻¹) := by
      rw [Finset.mul_sum]
    _ ≤ p R*1 := mul_le_mul_of_nonneg_left hl (p_nonneg R)
    _ = p R := mul_one _

theorem sperner_density_le (F : Finset (Finset α))
    (hanti : IsAntichain (fun s t : Finset α => s⊆t) (↑F : Set (Finset α))) :
    density F ≤ p ((Fintype.card α+1)/2) := by
  classical
  have hc : (F.card:ℚ)≤((Fintype.card α).choose (Fintype.card α/2):ℚ) :=
    by exact_mod_cast hanti.sperner
  exact (div_le_div_of_nonneg_right hc (by positivity : 0≤(2:ℚ)^Fintype.card α)).trans
    (binomProb_peak (Fintype.card α) (Fintype.card α/2))

/-- Weight of an actual subset. -/
def weightSum (w : α → ℚ) (s : Finset α) : ℚ := ∑ i ∈ s, w i

variable [DecidableEq α]

/-- Genuine full family of subsets satisfying a single real (here rational) weight equality. -/
def weightedLevel (w : α → ℚ) (H : ℚ) : Finset (Finset α) :=
  Finset.univ.powerset.filter (fun s => weightSum w s=H)

@[simp] theorem mem_weightedLevel {w : α→ℚ} {H : ℚ} {s : Finset α} :
    s∈weightedLevel w H ↔ weightSum w s=H := by
  simp [weightedLevel]

theorem weightSum_le_card {w : α→ℚ} (hw : ∀ i,w i≤1) (s : Finset α) :
    weightSum w s ≤ (s.card:ℚ) := by
  unfold weightSum
  calc
    (∑ i ∈ s, w i) ≤ ∑ _ ∈ s, (1:ℚ) := Finset.sum_le_sum (fun i _ => hw i)
    _ = _ := by simp [nsmul_eq_mul]

theorem weightSum_sdiff {w : α→ℚ} {s t : Finset α} (hst : s⊆t) :
    weightSum w t = weightSum w s + weightSum w (t \ s) := by
  unfold weightSum
  rw [add_comm]
  exact (Finset.sum_sdiff hst).symm

/-- A proper subset loses more than gap when every bit weighs more than gap≥0. -/
theorem weightSum_gap {w : α→ℚ} {s t : Finset α} {gap : ℚ}
    (hgap : 0≤gap) (hw : ∀ i,gap<w i) (hst : s⊆t) (hne : s≠t) :
    gap < weightSum w t-weightSum w s := by
  have hdiff : (t \ s).Nonempty := by
    by_contra hh
    apply hne
    ext x
    constructor
    · exact fun hx => hst hx
    · intro hx
      by_contra hn
      exact hh ⟨x, Finset.mem_sdiff.mpr ⟨hx, hn⟩⟩
  obtain ⟨x,hx⟩ := hdiff
  have hb : w x≤weightSum w (t \ s) := by
    unfold weightSum
    exact Finset.single_le_sum (fun i _=> hgap.trans (hw i).le) hx
  rw [weightSum_sdiff hst]
  linarith [hw x]

/-- Any actual family living in a weight interval shorter than one bit is an antichain. -/
theorem antichain_of_weight_window (F : Finset (Finset α)) {w : α→ℚ}
    {lo hi : ℚ} (hlo : lo≤hi) (hw : ∀ i,hi-lo<w i)
    (hwin : ∀ s∈F, lo≤weightSum w s ∧ weightSum w s≤hi) :
    IsAntichain (fun s t : Finset α => s⊆t) (↑F : Set (Finset α)) := by
  intro s hs t ht hne hst
  have h := weightSum_gap (w:=w) (gap:=hi-lo) (by linarith) hw hst hne
  have hs' := hwin s hs
  have ht' := hwin t ht
  linarith [hs'.1, ht'.2]

theorem weighted_level_antichain {w : α→ℚ} {H : ℚ} (hw : ∀ i,0<w i) :
    IsAntichain (fun s t : Finset α => s⊆t)
      (↑(weightedLevel w H) : Set (Finset α)) := by
  apply antichain_of_weight_window (weightedLevel w H) (w:=w) (lo:=H) (hi:=H) le_rfl
  · simpa using hw
  · intro s hs
    have h := mem_weightedLevel.mp hs
    simp [h]

theorem weight_window_rank {w : α→ℚ} {R : ℕ} {lo : ℚ}
    (hw : ∀ i,w i≤1) (hr : (R:ℚ)-1<lo) {s : Finset α}
    (hs : lo≤weightSum w s) : R≤s.card := by
  have h := weightSum_le_card hw s
  by_contra! hn
  have hc : ((s.card:ℕ):ℚ)+1≤(R:ℚ) :=
    by exact_mod_cast (show s.card+1≤R by omega)
  linarith

/-- LYM with target rank information and an arbitrary actual subfamily. -/
theorem weight_window_density_le (F : Finset (Finset α)) {w : α→ℚ}
    {lo hi : ℚ} {R : ℕ} (hlo : lo≤hi) (hgap : ∀ i,hi-lo<w i)
    (hw : ∀ i,w i≤1) (hr : (R:ℚ)-1<lo)
    (hwin : ∀ s∈F,lo≤weightSum w s ∧ weightSum w s≤hi) : density F≤p R := by
  exact antichain_density_le_p F (antichain_of_weight_window F hlo hgap hwin)
    (fun s hs=>weight_window_rank hw hr (hwin s hs).1)

theorem weighted_level_density_le_of_lt {w : α→ℚ} {H : ℚ} {R : ℕ}
    (hwpos : ∀ i,0<w i) (hwle : ∀ i,w i≤1) (hr : (R:ℚ)-1<H) :
    density (weightedLevel w H)≤p R := by
  exact antichain_density_le_p (weightedLevel w H) (weighted_level_antichain hwpos)
    (fun s hs=>weight_window_rank hwle hr (mem_weightedLevel.mp hs).symm.le)

theorem weighted_level_density_le {w : α→ℚ} {H : ℚ}
    (hwpos : ∀ i,0<w i) (hwle : ∀ i,w i≤1) :
    density (weightedLevel w H)≤p (Nat.ceil H) := by
  exact antichain_density_le_p (weightedLevel w H) (weighted_level_antichain hwpos)
    (fun s hs => Nat.ceil_le.mpr ((mem_weightedLevel.mp hs).symm.le.trans
      (weightSum_le_card hwle s)))

theorem weighted_level_union_antichain {w : α→ℚ} {lo hi : ℚ}
    (hlo : lo≤hi) (hw : ∀ i,hi-lo<w i) :
    IsAntichain (fun s t : Finset α => s⊆t)
      (↑(weightedLevel w lo ∪ weightedLevel w hi) : Set (Finset α)) := by
  apply antichain_of_weight_window (weightedLevel w lo ∪ weightedLevel w hi) hlo hw
  intro s hs
  rcases Finset.mem_union.mp hs with h|h
  · have hh := mem_weightedLevel.mp h
    simp [hh,hlo]
  · have hh := mem_weightedLevel.mp h
    simp [hh,hlo]

theorem weighted_level_union_density_le {w : α→ℚ} {lo hi : ℚ} {R : ℕ}
    (hlo : lo≤hi) (hw : ∀ i,hi-lo<w i) (hwle : ∀ i,w i≤1)
    (hr : (R:ℚ)-1<lo) :
    density (weightedLevel w lo ∪ weightedLevel w hi)≤p R := by
  exact antichain_density_le_p _ (weighted_level_union_antichain hlo hw)
    (fun s hs=>weight_window_rank hwle hr (by
      rcases Finset.mem_union.mp hs with h|h
      · exact (mem_weightedLevel.mp h).symm.le
      · exact hlo.trans (mem_weightedLevel.mp h).symm.le))

end

#print axioms antichain_density_le_p
#print axioms sperner_density_le
#print axioms weightSum_gap
#print axioms weighted_level_density_le
#print axioms weighted_level_union_density_le

end ACZ

