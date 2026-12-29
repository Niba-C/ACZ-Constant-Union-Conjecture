import ACZ.Dense
import ACZ.EqualityConverse
import Mathlib.Tactic.Ring

namespace ACZ

universe u

/-- When the selector is the whole ground set, no pivot coordinate exists. -/
theorem FullCubeModel.eq_singleton_of_selector_univ
    {α : Type u} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} (M : FullCubeModel A)
    (hU : M.selector = Finset.univ) :
    A = {(Finset.univ : Finset α)} := by
  classical
  have hno (i : Fin M.d) : False := by
    apply M.X_not_selector (M.pivot_mem_X i)
    rw [hU]
    exact Finset.mem_univ _
  have hempty (s : Finset (Fin M.d)) : s = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false]
    exact fun _ => hno i
  ext a
  constructor
  · intro ha
    rw [M.members] at ha
    change a ∈ Finset.univ.image (modeledSet M.kind) at ha
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    rw [hempty s]
    change M.selector ∈ ({(Finset.univ : Finset α)} : Finset (Finset α))
    rw [hU]
    exact Finset.mem_singleton_self _
  · intro ha
    have hae : a = Finset.univ := Finset.mem_singleton.mp ha
    subst a
    rw [← hU]
    exact M.model_mem ∅

/-- The singleton-full/layer form, with either order of the two families. -/
def DenseEqualityForm {α : Type u} [Fintype α] [DecidableEq α]
    (l : ℕ) (A B : Finset (Finset α)) : Prop :=
  (A = {(Finset.univ : Finset α)} ∧
    B = (Finset.univ : Finset α).powersetCard l) ∨
  (B = {(Finset.univ : Finset α)} ∧
    A = (Finset.univ : Finset α).powersetCard l)

/-- If one family is the singleton of the whole ground and the
product is the dense optimum, its partner is the whole layer. -/
theorem layer_of_singleton_full {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (h : ExactCross l A B)
    (he : A.card * B.card = Nat.choose (Fintype.card α) l)
    (hA : A = {(Finset.univ : Finset α)}) :
    B = (Finset.univ : Finset α).powersetCard l := by
  classical
  have hmem : (Finset.univ : Finset α) ∈ A := by
    rw [hA]
    exact Finset.mem_singleton_self _
  have hsub : B ⊆ (Finset.univ : Finset α).powersetCard l := by
    intro b hb
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    simpa using h _ hmem b hb
  rw [hA, Finset.card_singleton, one_mul] at he
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_powersetCard, Finset.card_univ, he]

/-- At n=2*l−1 the uniform equality theorem forces the
singleton-full/layer form. -/
theorem dense_equality_boundary {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (hl : 0 < l)
    (hn : Fintype.card α = 2*l-1) (h : ExactCross l A B)
    (he : A.card * B.card = Nat.choose (Fintype.card α) l) :
    DenseEqualityForm l A B := by
  classical
  let n := Fintype.card α
  have hln : l ≤ n := by dsimp [n]; omega
  have hnext : n+1 = 2*l := by dsimp [n]; omega
  have hlprev : l-1+1=l := by omega
  have hsym := Nat.choose_symm (n := n) (k := l) hln
  rw [show n-l=l-1 by dsimp [n]; omega] at hsym
  have hchoose : Nat.choose (2*l) l = 2 * Nat.choose n l := by
    have hp := Nat.choose_succ_succ n (l-1)
    change Nat.choose (n+1) (l-1+1) =
      Nat.choose n (l-1) + Nat.choose n (l-1+1) at hp
    rw [hnext, hlprev, hsym] at hp
    omega
  have hpow : (4:ℕ)^l = 2 * 2^n := by
    calc
      _ = 2^(2*l) := by rw [pow_mul]; norm_num
      _ = 2^(n+1) := by rw [hnext]
      _ = _ := by rw [pow_succ]; ring
  have hscaled : A.card * B.card * 4^l =
      Nat.choose (2*l) l * 2^Fintype.card α := by
    change A.card * B.card * 4^l = Nat.choose (2*l) l * 2^n
    rw [he, hpow, hchoose]
    ring
  have finish {C D : Finset (Finset α)} (E : EqualityForm l C D)
      (hc : ExactCross l C D)
      (hec : C.card * D.card = Nat.choose (Fintype.card α) l) :
      C = {(Finset.univ : Finset α)} ∧
        D = (Finset.univ : Finset α).powersetCard l := by
    have hc_le : E.model.selector.card ≤ Fintype.card α :=
      Finset.card_le_univ _
    have hc_eq : E.model.selector.card = Fintype.card α := by
      rcases E.selector_size with h1|h2 <;> omega
    have hU : E.model.selector = Finset.univ := Finset.eq_univ_of_card E.model.selector hc_eq
    have hs := E.model.eq_singleton_of_selector_univ hU
    exact ⟨hs, layer_of_singleton_full hc hec hs⟩
  rcases (acz_equality_iff hl A B).mp ⟨h,hscaled⟩ with hA|hB
  · obtain ⟨E⟩ := hA
    exact Or.inl (finish E h he)
  · obtain ⟨E⟩ := hB
    exact Or.inr (finish E h.symm (by simpa only [Nat.mul_comm B.card A.card] using he))

end ACZ

#print axioms ACZ.FullCubeModel.eq_singleton_of_selector_univ
#print axioms ACZ.layer_of_singleton_full
#print axioms ACZ.dense_equality_boundary

