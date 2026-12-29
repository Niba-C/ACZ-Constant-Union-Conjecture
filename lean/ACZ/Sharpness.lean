import ACZ.AffineBits
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ACZ

/-- Actual sharp construction: one fixed set, and all unions of an
    l-subset of it with an arbitrary subset of its complement. -/
def sharpFamily {α : Type*} [Fintype α] [DecidableEq α]
    (l : ℕ) (H : Finset α) : Finset (Finset α) :=
  ((H.powersetCard l).product ((Finset.univ \ H).powerset)).image
    (fun q => q.1 ∪ q.2)

theorem union_inter_block {α : Type*} [Fintype α] [DecidableEq α]
    {H a b : Finset α} (ha : a ⊆ H) (hb : b ⊆ Finset.univ \ H) :
    (a ∪ b) ∩ H = a := by
  ext i
  constructor
  · intro hi
    obtain ⟨hab, hH⟩ := Finset.mem_inter.mp hi
    rcases Finset.mem_union.mp hab with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp (hb h)).2 hH).elim
  · intro hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hi, ha hi⟩

theorem union_sdiff_block {α : Type*} [Fintype α] [DecidableEq α]
    {H a b : Finset α} (ha : a ⊆ H) (hb : b ⊆ Finset.univ \ H) :
    (a ∪ b) \ H = b := by
  ext i
  constructor
  · intro hi
    obtain ⟨hab, hH⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp hab with h | h
    · exact (hH (ha h)).elim
    · exact h
  · intro hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hi, (Finset.mem_sdiff.mp (hb hi)).2⟩

theorem sharpFamily_cross {α : Type*} [Fintype α] [DecidableEq α]
    (l : ℕ) (H : Finset α) :
    ExactCross l ({H} : Finset (Finset α)) (sharpFamily l H) := by
  intro a ha b hb
  have ha' : a = H := Finset.mem_singleton.mp ha
  subst a
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
  have hsub := (Finset.mem_powersetCard.mp h1).1
  have hc := (Finset.mem_powersetCard.mp h1).2
  have hbsub := Finset.mem_powerset.mp h2
  rw [Finset.inter_comm, union_inter_block hsub hbsub]
  exact hc

theorem sharpFamily_card {α : Type*} [Fintype α] [DecidableEq α]
    (l : ℕ) (H : Finset α) :
    (sharpFamily l H).card =
      H.card.choose l * 2 ^ ((Finset.univ : Finset α) \ H).card := by
  unfold sharpFamily
  have hInj : Set.InjOn (fun q : Finset α × Finset α => q.1 ∪ q.2)
      ↑((H.powersetCard l).product ((Finset.univ \ H).powerset)) := by
    intro q hq q' hq' he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hq'
    have hsub := (Finset.mem_powersetCard.mp h1).1
    have hsub' := (Finset.mem_powersetCard.mp h1').1
    have hb := Finset.mem_powerset.mp h2
    have hb' := Finset.mem_powerset.mp h2'
    apply Prod.ext
    · have h := congrArg (fun t : Finset α => t ∩ H) he
      rw [union_inter_block hsub hb, union_inter_block hsub' hb'] at h
      exact h
    · have h := congrArg (fun t : Finset α => t \ H) he
      rw [union_sdiff_block hsub hb, union_sdiff_block hsub' hb'] at h
      exact h
  rw [Finset.card_image_of_injOn hInj]
  change ((H.powersetCard l) ×ˢ ((Finset.univ \ H).powerset)).card =
    H.card.choose l * 2 ^ ((Finset.univ : Finset α) \ H).card
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powerset]

theorem central_choose_double {l : ℕ} (hl : 0 < l) :
    Nat.choose (2*l) l = 2 * Nat.choose (2*l-1) l := by
  have hle : l ≤ 2*l-1 := by omega
  have hsym : Nat.choose (2*l-1) (l-1) = Nat.choose (2*l-1) l := by
    have hh := Nat.choose_symm hle
    rw [show 2*l-1-l = l-1 by omega] at hh
    exact hh
  have hh := Nat.choose_succ_succ (2*l-1) (l-1)
  rw [show (2*l-1).succ = 2*l by omega, show (l-1).succ=l by omega, hsym] at hh
  omega

/-- The universal scaled upper bound is attained for every sufficiently
    large ground, including the first possible sharp ground 2l-1. -/
theorem acz_attains {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) (hn : 2*l-1 ≤ Fintype.card α) :
    ∃ A B : Finset (Finset α), A.Nonempty ∧ B.Nonempty ∧ ExactCross l A B ∧
      A.card * B.card * 4 ^ l = Nat.choose (2*l) l * 2 ^ Fintype.card α := by
  classical
  obtain ⟨H, _, hH⟩ := Finset.exists_subset_card_eq
    (n := 2*l-1) (s := (Finset.univ : Finset α)) (by simpa only [Finset.card_univ] using hn)
  let B := sharpFamily l H
  have hc : B.card = Nat.choose (2*l-1) l * 2 ^ (Fintype.card α - (2*l-1)) := by
    unfold B
    rw [sharpFamily_card, hH, Finset.card_sdiff_of_subset (Finset.subset_univ H),
      Finset.card_univ, hH]
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    rw [hc]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  refine ⟨{H}, B, Finset.singleton_nonempty _, hB, sharpFamily_cross l H, ?_⟩
  rw [Finset.card_singleton, one_mul, hc, central_choose_double hl]
  have hpow : (4 : ℕ)^l = 2^(2*l) := by
    rw [pow_mul]
    norm_num
  rw [hpow]
  rw [mul_assoc, ← pow_add]
  rw [show Fintype.card α - (2*l-1) + 2*l = Fintype.card α + 1 by omega, pow_succ]
  ring

end ACZ

#print axioms ACZ.sharpFamily_cross
#print axioms ACZ.sharpFamily_card
#print axioms ACZ.acz_attains
