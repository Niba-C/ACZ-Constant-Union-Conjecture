import ACZ.FullCubeClosure
import ACZ.EqualityDensity

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

theorem exists_extend_card {D T : Finset α} {l : ℕ} (hD : D ⊆ T)
    (hlo : D.card ≤ l) (hhi : l ≤ T.card) :
    ∃ q : Finset α, q ⊆ T ∧ D ⊆ q ∧ q.card = l := by
  classical
  have hsz : l - D.card ≤ (T \ D).card := by
    rw [Finset.card_sdiff_of_subset hD]
    omega
  obtain ⟨R,hR,hRc⟩ := Finset.exists_subset_card_eq hsz
  have hRT : R ⊆ T := fun i hi => (Finset.mem_sdiff.mp (hR hi)).1
  have hd : Disjoint D R := Finset.disjoint_left.mpr (fun i hi hir =>
    (Finset.mem_sdiff.mp (hR hir)).2 hi)
  refine ⟨D ∪ R, Finset.union_subset hD hRT, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hd, hRc]
  omega

theorem FullCubeModel.card_X_pos (M : FullCubeModel A) (i : Fin M.d) :
    0 < (M.X i).card := Finset.card_pos.mpr ⟨M.pivot i, M.pivot_mem_X i⟩

theorem FullCubeModel.Y_inter_of_restrict (M : FullCubeModel A)
    {b q r : Finset α} (h : M.restrict b = (q,r)) (i : Fin M.d) :
    b ∩ M.Y i = q ∩ M.Y i := by
  have hT := congrArg Prod.fst h
  change b ∩ M.selector = q at hT
  rw [← hT]
  ext t
  simp only [Finset.mem_inter]
  have hy : t ∈ M.Y i → t ∈ M.selector := fun ht => M.Y_subset_selector i ht
  tauto

/-- Equality means that every selector subset and every assignment
    outside the selector and pivots is attainable. In particular the
    count from each negative block must permit both extreme assignments
    in the corresponding positive block minus its pivot. -/
theorem FullCubeModel.selector_count_limits (M : FullCubeModel A)
    (h : ExactCross l A B) (heq : B.card = (M.selectorPairs l).card)
    (q : Finset α) (hq : q ⊆ M.selector) (hql : q.card = l) (i : Fin M.d) :
    (M.X i).card - 1 ≤ (q ∩ M.Y i).card ∧ (q ∩ M.Y i).card ≤ 1 := by
  classical
  let D := M.X i \ {M.pivot i}
  have hD : D ⊆ M.rest := M.X_sdiff_pivot_subset_rest i
  have hp0 : (q, (∅ : Finset α)) ∈ M.selectorPairs l :=
    Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hq, hql⟩,
      Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hp1 : (q,D) ∈ M.selectorPairs l :=
    Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hq, hql⟩,
      Finset.mem_powerset.mpr hD⟩
  obtain ⟨b₀,hb₀,he₀⟩ := M.restrict_surjective_of_card_eq h heq _ hp0
  obtain ⟨b₁,hb₁,he₁⟩ := M.restrict_surjective_of_card_eq h heq _ hp1
  have hR0 := congrArg Prod.snd he₀
  have hR1 := congrArg Prod.snd he₁
  change b₀ ∩ M.rest = ∅ at hR0
  change b₁ ∩ M.rest = D at hR1
  have hY0 := M.Y_inter_of_restrict he₀ i
  have hY1 := M.Y_inter_of_restrict he₁ i
  have hXs : b₀ ∩ M.X i ⊆ {M.pivot i} := by
    intro t ht
    have hb := (Finset.mem_inter.mp ht).1
    have hx := (Finset.mem_inter.mp ht).2
    by_contra hn
    have hd : t ∈ D := Finset.mem_sdiff.mpr ⟨hx,hn⟩
    have hr : t ∈ b₀ ∩ M.rest := Finset.mem_inter.mpr ⟨hb, hD hd⟩
    rw [hR0] at hr
    exact Finset.notMem_empty _ hr
  have hDs : D ⊆ b₁ ∩ M.X i := by
    intro t ht
    have hr : t ∈ b₁ ∩ M.rest := by rwa [hR1]
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1, (Finset.mem_sdiff.mp ht).1⟩
  have hDcard : D.card = (M.X i).card-1 := by
    unfold D
    rw [Finset.card_sdiff_of_subset (by
      intro t ht
      have hh : t = M.pivot i := Finset.mem_singleton.mp ht
      subst t
      exact M.pivot_mem_X i), Finset.card_singleton]
  have h0 := Finset.card_le_card hXs
  rw [Finset.card_singleton, M.match_count h hb₀ i, hY0] at h0
  have h1 := Finset.card_le_card hDs
  rw [hDcard, M.match_count h hb₁ i, hY1] at h1
  exact ⟨h1,h0⟩

def FullCubeModel.StandardSizes (M : FullCubeModel A) : Prop :=
  ∀ i, (M.X i).card = 1 ∧ (M.Y i).card ≤ 1

/-- The exceptional original orientation at l=1. It becomes a standard
    block construction after exchanging the two families. -/
def FullCubeModel.ExceptionalOneSizes (M : FullCubeModel A) : Prop :=
  ∃ i, 1 ≤ (M.X i).card ∧ (M.X i).card ≤ 2 ∧ M.Y i = M.selector ∧
    ((M.X i).card = 2 ∨ (M.Y i).card = 2) ∧
      ∀ j, j ≠ i → (M.X j).card = 1 ∧ M.Y j = ∅

theorem FullCubeModel.sizes_two_le (M : FullCubeModel A)
    (h : ExactCross l A B) (heq : B.card = (M.selectorPairs l).card)
    (hl : 2 ≤ l) (hκ : M.selector.card = 2*l-1 ∨ M.selector.card = 2*l) :
    M.StandardSizes := by
  classical
  have hκgt : l < M.selector.card := by rcases hκ with hκ | hκ <;> omega
  have hY : ∀ i, (M.Y i).card ≤ 1 := by
    intro i
    by_contra! hh
    obtain ⟨D,hD,hDc⟩ := Finset.exists_subset_card_eq
      (s:=M.Y i) (n:=2) (by omega)
    obtain ⟨q,hq,hDq,hqc⟩ := exists_extend_card (hD.trans (M.Y_subset_selector i))
      (by omega : D.card ≤ l) hκgt.le
    have hlim := (M.selector_count_limits h heq q hq hqc i).2
    have hDs : D ⊆ q ∩ M.Y i :=
      fun j hj => Finset.mem_inter.mpr ⟨hDq hj,hD hj⟩
    have hc := Finset.card_le_card hDs
    omega
  intro i
  refine ⟨?_,hY i⟩
  have hsz : l ≤ (M.selector \ M.Y i).card := by
    rw [Finset.card_sdiff_of_subset (M.Y_subset_selector i)]
    have hh := hY i
    omega
  obtain ⟨q,hq,hqc⟩ := Finset.exists_subset_card_eq hsz
  have hqT : q ⊆ M.selector := fun t ht => (Finset.mem_sdiff.mp (hq ht)).1
  have hz : q ∩ M.Y i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp ht
    exact (Finset.mem_sdiff.mp (hq h1)).2 h2
  have hlim := (M.selector_count_limits h heq q hqT hqc i).1
  rw [hz, Finset.card_empty] at hlim
  have hp := M.card_X_pos i
  omega

theorem FullCubeModel.sizes_one (M : FullCubeModel A)
    (h : ExactCross 1 A B) (heq : B.card = (M.selectorPairs 1).card)
    (hκ : M.selector.card = 1 ∨ M.selector.card = 2) :
    M.StandardSizes ∨ M.ExceptionalOneSizes := by
  classical
  have hT : 0 < M.selector.card := by rcases hκ with hκ | hκ <;> omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hT
  have hq : ({t} : Finset α) ⊆ M.selector := by simpa using ht
  have hXle : ∀ i, (M.X i).card ≤ 2 := by
    intro i
    have hh := M.selector_count_limits h heq {t} hq (Finset.card_singleton _) i
    omega
  have hYle : ∀ i, (M.Y i).card ≤ 2 := by
    intro i
    have hh := Finset.card_le_card (M.Y_subset_selector i)
    rcases hκ with hκ|hκ <;> omega
  by_cases hstd : M.StandardSizes
  · exact Or.inl hstd
  right
  unfold FullCubeModel.StandardSizes at hstd
  push_neg at hstd
  obtain ⟨i, hi⟩ := hstd
  have hXi := M.card_X_pos i
  have hX := hXle i
  have hY := hYle i
  have hex : (M.X i).card = 2 ∨ (M.Y i).card = 2 := by
    by_contra! hn
    have hXi1 : (M.X i).card = 1 := by omega
    have hh := hi hXi1
    omega
  have hYi : M.Y i = M.selector := by
    apply Finset.eq_of_subset_of_card_le (M.Y_subset_selector i)
    rcases hex with hX2 | hY2
    · apply Finset.card_le_card
      intro z hz
      have hq' : ({z} : Finset α) ⊆ M.selector := by simpa using hz
      have hh := (M.selector_count_limits h heq {z} hq' (Finset.card_singleton _) i).1
      rw [hX2] at hh
      by_contra hn
      have hz0 : ({z} : Finset α) ∩ M.Y i = ∅ := by simp [hn]
      rw [hz0, Finset.card_empty] at hh
      omega
    · rcases hκ with hκ|hκ <;> omega
  refine ⟨i, by omega, hX, hYi, hex, ?_⟩
  intro j hj
  have hjY : M.Y j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hz' : z ∈ M.Y i := by rw [hYi]; exact M.Y_subset_selector j hz
    have h1 := (M.mem_Y j z).mp hz
    have h2 := (M.mem_Y i z).mp hz'
    rw [h1] at h2
    exact hj (CoordKind.neg.inj h2)
  have hlim := (M.selector_count_limits h heq {t} hq (Finset.card_singleton _) j).1
  rw [hjY, Finset.inter_empty, Finset.card_empty] at hlim
  have hjX := M.card_X_pos j
  exact ⟨by omega,hjY⟩

/-- Exact description of an equality pair with a full cube on its first
    side. The exceptional l=1 orientation is recorded explicitly. -/
structure EqualityForm (l : ℕ) (A B : Finset (Finset α)) where
  model : FullCubeModel A
  selector_size : model.selector.card = 2*l-1 ∨ model.selector.card = 2*l
  complete : B = model.matchingFamily l
  sizes : model.StandardSizes ∨ (l = 1 ∧ model.ExceptionalOneSizes)

theorem FullCubeModel.classify_eq (M : FullCubeModel A) (hl : 0 < l)
    (h : ExactCross l A B)
    (heq : A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α) :
    Nonempty (EqualityForm l A B) := by
  obtain ⟨hκ,hcard⟩ := M.equality_selector hl h heq
  refine ⟨⟨M,hκ,M.eq_matching_of_pair_card h hcard,?_⟩⟩
  by_cases h2 : 2 ≤ l
  · exact Or.inl (M.sizes_two_le h hcard h2 hκ)
  · have h1 : l=1 := by omega
    subst l
    have hκ' : M.selector.card=1 ∨ M.selector.card=2 := by simpa using hκ
    rcases M.sizes_one h hcard hκ' with hstd|hex
    · exact Or.inl hstd
    · exact Or.inr ⟨rfl,hex⟩

/-- Complete necessary structural description of all equality pairs. -/
theorem acz_equality_classification {l : ℕ} (hl : 0 < l)
    (A B : Finset (Finset α)) (h : ExactCross l A B)
    (heq : A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α) :
    Nonempty (EqualityForm l A B) ∨ Nonempty (EqualityForm l B A) := by
  rcases acz_equality_fullCube hl h heq with hA | hB
  · obtain ⟨M⟩ := hA
    exact Or.inl (M.classify_eq hl h heq)
  · obtain ⟨M⟩ := hB
    exact Or.inr (M.classify_eq hl h.symm (by simpa only [Nat.mul_comm B.card A.card] using heq))

end
end ACZ

#print axioms ACZ.FullCubeModel.selector_count_limits
#print axioms ACZ.FullCubeModel.sizes_two_le
#print axioms ACZ.FullCubeModel.sizes_one
#print axioms ACZ.acz_equality_classification
