import ACZ.EqualityStructure
import ACZ.Sharpness
import Mathlib.Tactic.Ring

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

theorem FullCubeModel.pivotChoice_subset_pivotSet (M : FullCubeModel A)
    (L : Finset (Fin M.d)) : L.map M.pivot ⊆ M.pivotSet := by
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
  exact M.pivot_mem_pivotSet i

theorem FullCubeModel.pivotChoice_inter_X (M : FullCubeModel A)
    (L : Finset (Fin M.d)) (i : Fin M.d) :
    L.map M.pivot ∩ M.X i = if i ∈ L then {M.pivot i} else ∅ := by
  ext t
  constructor
  · intro ht
    obtain ⟨hp,hX⟩ := Finset.mem_inter.mp ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hp
    have hji := M.pivot_in_X_unique hX
    subst j
    simp [hj]
  · intro ht
    by_cases hi : i ∈ L
    · simp only [hi, if_true, Finset.mem_singleton] at ht
      subst t
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨i,hi,rfl⟩, M.pivot_mem_X i⟩
    · simp [hi] at ht

/-- Every allowed selector and every residual assignment can be extended
    if the block-size limits hold for each selector. This proves the
    converse to the necessary equality limits by choosing the pivot bit. -/
theorem FullCubeModel.realize_restriction (M : FullCubeModel A)
    (q r : Finset α) (hq : q ⊆ M.selector) (hql : q.card = l) (hr : r ⊆ M.rest)
    (hlim : ∀ i, (M.X i).card - 1 ≤ (q ∩ M.Y i).card ∧ (q ∩ M.Y i).card ≤ 1) :
    ∃ b ∈ M.matchingFamily l, M.restrict b = (q,r) := by
  classical
  let L : Finset (Fin M.d) := Finset.univ.filter fun i =>
    (r ∩ M.X i).card < (q ∩ M.Y i).card
  let P := L.map M.pivot
  let b := q ∪ r ∪ P
  have hP : P ⊆ M.pivotSet := M.pivotChoice_subset_pivotSet L
  have hrT : ∀ t ∈ r, t ∉ M.selector := by
    intro t ht hT
    exact (Finset.mem_sdiff.mp (hr ht)).2 (Finset.mem_union_left _ hT)
  have hrP : ∀ t ∈ r, t ∉ M.pivotSet := by
    intro t ht hP'
    exact (Finset.mem_sdiff.mp (hr ht)).2 (Finset.mem_union_right _ hP')
  have hPT : ∀ t ∈ P, t ∉ M.selector := by
    intro t ht
    exact Finset.disjoint_left.mp M.pivotSet_disjoint_selector (hP ht)
  have hqR : ∀ t ∈ q, t ∉ M.rest := by
    intro t ht hR
    exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ (hq ht))
  have hPR : ∀ t ∈ P, t ∉ M.rest := by
    intro t ht hR
    exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ (hP ht))
  have hbT : b ∩ M.selector = q := by
    ext t
    simp only [b, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hq'|hr')|hp', hT⟩
      · exact hq'
      · exact (hrT t hr' hT).elim
      · exact (hPT t hp' hT).elim
    · intro ht
      exact ⟨Or.inl (Or.inl ht), hq ht⟩
  have hbR : b ∩ M.rest = r := by
    ext t
    simp only [b, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hq'|hr')|hp', hR⟩
      · exact (hqR t hq' hR).elim
      · exact hr'
      · exact (hPR t hp' hR).elim
    · intro ht
      exact ⟨Or.inl (Or.inr ht), hr ht⟩
  have hbmatch : ∀ i, (b ∩ M.X i).card = (b ∩ M.Y i).card := by
    intro i
    have hy : b ∩ M.Y i = q ∩ M.Y i := by
      rw [← hbT]
      ext t
      simp only [Finset.mem_inter]
      have hh : t ∈ M.Y i → t ∈ M.selector := fun ht => M.Y_subset_selector i ht
      tauto
    rw [hy]
    have hx : b ∩ M.X i = (r ∩ M.X i) ∪ (P ∩ M.X i) := by
      ext t
      simp only [b, Finset.mem_inter, Finset.mem_union]
      have hh : t ∈ M.X i → t ∉ q := fun hx' hq' =>
        M.X_not_selector hx' (hq hq')
      tauto
    have hd : Disjoint (r ∩ M.X i) (P ∩ M.X i) :=
      Finset.disjoint_left.mpr (fun t ht hp' =>
        hrP t ((Finset.mem_inter.mp ht).1) (hP (Finset.mem_inter.mp hp').1))
    have hrc : (r ∩ M.X i).card ≤ (M.X i).card-1 := by
      have hsub : r ∩ M.X i ⊆ M.X i \ {M.pivot i} := by
        intro t ht
        obtain ⟨hrt,hx'⟩ := Finset.mem_inter.mp ht
        apply Finset.mem_sdiff.mpr
        refine ⟨hx',?_⟩
        intro hp'
        have he := Finset.mem_singleton.mp hp'
        subst t
        exact hrP _ hrt (M.pivot_mem_pivotSet i)
      have hh := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (by
        intro t ht
        have he := Finset.mem_singleton.mp ht
        subst t
        exact M.pivot_mem_X i), Finset.card_singleton] at hh
      exact hh
    have hpX : P ∩ M.X i = if i ∈ L then {M.pivot i} else ∅ :=
      M.pivotChoice_inter_X L i
    rw [hx, Finset.card_union_of_disjoint hd, hpX]
    obtain ⟨hlo,hhi⟩ := hlim i
    by_cases hlt : (r ∩ M.X i).card < (q ∩ M.Y i).card
    · have hi : i ∈ L := by simp [L,hlt]
      rw [if_pos hi, Finset.card_singleton]
      omega
    · have hi : i ∉ L := by simp [L,hlt]
      rw [if_neg hi, Finset.card_empty]
      omega
  refine ⟨b,(M.mem_matchingFamily l b).mpr ⟨by rwa [hbT],hbmatch⟩,?_⟩
  exact Prod.ext hbT hbR

theorem FullCubeModel.card_pairs_of_limits (M : FullCubeModel A)
    (hlim : ∀ q : Finset α, q ⊆ M.selector → q.card = l →
      ∀ i, (M.X i).card - 1 ≤ (q ∩ M.Y i).card ∧ (q ∩ M.Y i).card ≤ 1) :
    (M.matchingFamily l).card = (M.selectorPairs l).card := by
  have hc := M.exactCross_matching l
  apply Nat.le_antisymm (M.card_le_pairs hc)
  rw [← Finset.card_image_of_injOn (M.restrict_injective hc)]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq',hr'⟩ := Finset.mem_product.mp hq
  obtain ⟨hqs,hqc⟩ := Finset.mem_powersetCard.mp hq'
  obtain ⟨b,hb,hr⟩ := M.realize_restriction q.1 q.2 hqs hqc
    (Finset.mem_powerset.mp hr') (hlim q.1 hqs hqc)
  exact Finset.mem_image.mpr ⟨b,hb,hr⟩

theorem FullCubeModel.limits_of_sizes (M : FullCubeModel A)
    (hsizes : M.StandardSizes ∨ (l=1 ∧ M.ExceptionalOneSizes)) :
    ∀ q : Finset α, q ⊆ M.selector → q.card=l →
      ∀ i, (M.X i).card-1 ≤ (q ∩ M.Y i).card ∧ (q ∩ M.Y i).card≤1 := by
  intro q hq hqc i
  rcases hsizes with hstd | ⟨h1,hex⟩
  · obtain ⟨hx,hy⟩ := hstd i
    have hsub : q ∩ M.Y i ⊆ M.Y i := Finset.inter_subset_right
    have hc := Finset.card_le_card hsub
    omega
  · obtain ⟨j,hxlo,hxhi,hy,_,hother⟩ := hex
    by_cases hij : i = j
    · subst i
      rw [hy, Finset.inter_eq_left.mpr hq, hqc,h1]
      omega
    · obtain ⟨hx,hy'⟩ := hother i hij
      rw [hx,hy',Finset.inter_empty,Finset.card_empty]
      omega

theorem EqualityForm.exactCross {l : ℕ} {A B : Finset (Finset α)}
    (E : EqualityForm l A B) : ExactCross l A B := by
  intro a ha b hb
  have hb' : b ∈ E.model.matchingFamily l :=
    Eq.mp (congrArg (fun D : Finset (Finset α) => b∈D) E.complete) hb
  exact E.model.exactCross_matching l a ha b hb'

theorem EqualityForm.product_eq {l : ℕ} {A B : Finset (Finset α)}
    (E : EqualityForm l A B) (hl : 0<l) :
    A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α := by
  let M := E.model
  have hA := M.card_of_model
  have hB : B.card = M.selector.card.choose l * 2^M.rest.card := by
    have h := M.card_pairs_of_limits (M.limits_of_sizes E.sizes)
    rw [M.card_pairs] at h
    rw [E.complete]
    exact h
  have hd := M.card_parts
  have hpow : (4:ℕ)^l = 2^(2*l) := by rw [pow_mul]; norm_num
  rw [hA,hB,hpow]
  calc
    2^M.d * (M.selector.card.choose l * 2^M.rest.card) * 2^(2*l) =
        M.selector.card.choose l * 2^(M.d + M.rest.card + 2*l) := by
      rw [pow_add,pow_add]
      ring
    _ = _ := by
      rcases E.selector_size with hκ|hκ
      · change M.selector.card = 2*l-1 at hκ
        rw [hκ, central_choose_double hl]
        rw [show M.d + M.rest.card + 2*l = Fintype.card α+1 by omega,pow_succ]
        ring
      · change M.selector.card = 2*l at hκ
        rw [hκ, show M.d + M.rest.card + 2*l = Fintype.card α by omega]

/-- Exact structural iff for equality, with the l=1 orientation
    exception spelled out rather than requiring a particular swap. -/
theorem acz_equality_iff {l : ℕ} (hl : 0<l) (A B : Finset (Finset α)) :
    (ExactCross l A B ∧
      A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α) ↔
    (Nonempty (EqualityForm l A B) ∨ Nonempty (EqualityForm l B A)) := by
  constructor
  · rintro ⟨h,heq⟩
    exact acz_equality_classification hl A B h heq
  · intro h
    rcases h with hA | hB
    · obtain ⟨E⟩ := hA
      exact ⟨E.exactCross,E.product_eq hl⟩
    · obtain ⟨E⟩ := hB
      exact ⟨E.exactCross.symm, by simpa only [Nat.mul_comm B.card A.card] using E.product_eq hl⟩

end
end ACZ

#print axioms ACZ.FullCubeModel.realize_restriction
#print axioms ACZ.EqualityForm.product_eq
#print axioms ACZ.acz_equality_iff
