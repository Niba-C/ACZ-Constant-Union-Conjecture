import ACZ.FullCube
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ACZ

open scoped BigOperators
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

def FullCubeModel.X (M : FullCubeModel A) (i : Fin M.d) : Finset α :=
  Finset.univ.filter fun t => M.kind t = .pos i

def FullCubeModel.Y (M : FullCubeModel A) (i : Fin M.d) : Finset α :=
  Finset.univ.filter fun t => M.kind t = .neg i

def FullCubeModel.selector (M : FullCubeModel A) : Finset α :=
  modeledSet M.kind ∅

def FullCubeModel.pivotSet (M : FullCubeModel A) : Finset α :=
  Finset.univ.map M.pivot

def FullCubeModel.rest (M : FullCubeModel A) : Finset α :=
  Finset.univ \ (M.selector ∪ M.pivotSet)

theorem FullCubeModel.model_mem (M : FullCubeModel A) (s : Finset (Fin M.d)) :
    modeledSet M.kind s ∈ A := by
  have hh : modeledSet M.kind s ∈ modeledFamily M.kind :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  exact Eq.mp (congrArg (fun D : Finset (Finset α) => modeledSet M.kind s ∈ D)
    M.members.symm) hh

@[simp] theorem FullCubeModel.mem_X (M : FullCubeModel A) (i : Fin M.d) (t : α) :
    t ∈ M.X i ↔ M.kind t = .pos i := by simp [FullCubeModel.X]

@[simp] theorem FullCubeModel.mem_Y (M : FullCubeModel A) (i : Fin M.d) (t : α) :
    t ∈ M.Y i ↔ M.kind t = .neg i := by simp [FullCubeModel.Y]

theorem FullCubeModel.Y_subset_selector (M : FullCubeModel A) (i : Fin M.d) :
    M.Y i ⊆ M.selector := by
  intro t ht
  have hk := (M.mem_Y i t).mp ht
  simp [FullCubeModel.selector, modeledSet, kindVal, hk]

theorem FullCubeModel.X_not_selector (M : FullCubeModel A) {i : Fin M.d} {t : α}
    (ht : t ∈ M.X i) : t ∉ M.selector := by
  have hk := (M.mem_X i t).mp ht
  simp [FullCubeModel.selector, modeledSet, kindVal, hk]

theorem FullCubeModel.pivot_mem_X (M : FullCubeModel A) (i : Fin M.d) :
    M.pivot i ∈ M.X i := (M.mem_X i _).mpr (M.pivot_kind i)

theorem FullCubeModel.pivot_mem_pivotSet (M : FullCubeModel A) (i : Fin M.d) :
    M.pivot i ∈ M.pivotSet := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem FullCubeModel.pivot_in_X_unique (M : FullCubeModel A)
    {i j : Fin M.d} (h : M.pivot j ∈ M.X i) : j = i := by
  have hh := (M.mem_X i _).mp h
  rw [M.pivot_kind] at hh
  injection hh

theorem FullCubeModel.pivotSet_disjoint_selector (M : FullCubeModel A) :
    Disjoint M.pivotSet M.selector := by
  apply Finset.disjoint_left.mpr
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
  exact M.X_not_selector (M.pivot_mem_X i)

theorem FullCubeModel.X_sdiff_pivot_subset_rest (M : FullCubeModel A) (i : Fin M.d) :
    M.X i \ {M.pivot i} ⊆ M.rest := by
  intro t ht
  obtain ⟨hX, hneq⟩ := Finset.mem_sdiff.mp ht
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hu
  rcases Finset.mem_union.mp hu with hT | hP
  · exact M.X_not_selector hX hT
  · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hP
    have hj := M.pivot_in_X_unique hX
    subst j
    exact hneq (Finset.mem_singleton_self _)

theorem FullCubeModel.model_singleton (M : FullCubeModel A) (i : Fin M.d) :
    modeledSet M.kind {i} = (M.selector \ M.Y i) ∪ M.X i := by
  ext t
  cases hk : M.kind t <;>
    simp [modeledSet, FullCubeModel.selector, kindVal, hk, or_comm, and_comm]

theorem FullCubeModel.selector_count (M : FullCubeModel A) (h : ExactCross l A B)
    {b : Finset α} (hb : b ∈ B) : (b ∩ M.selector).card = l := by
  rw [Finset.inter_comm]
  exact h _ (M.model_mem ∅) b hb

theorem FullCubeModel.match_count (M : FullCubeModel A) (h : ExactCross l A B)
    {b : Finset α} (hb : b ∈ B) (i : Fin M.d) :
    (b ∩ M.X i).card = (b ∩ M.Y i).card := by
  let T := M.selector
  let X := M.X i
  let Y := M.Y i
  let N := modeledSet M.kind {i}
  have hT : (b ∩ T).card = l := M.selector_count h hb
  have hN : (b ∩ N).card = l := by
    rw [Finset.inter_comm]
    exact h _ (M.model_mem {i}) b hb
  have hY : Y ⊆ T := M.Y_subset_selector i
  have hNX : N = (T \ Y) ∪ X := M.model_singleton i
  have hX : X ⊆ N := by rw [hNX]; exact Finset.subset_union_right
  have h1 := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_inter (Finset.Subset.refl b) hY)
  have h2 := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_inter (Finset.Subset.refl b) hX)
  have hsdiff : (b ∩ T) \ (b ∩ Y) = (b ∩ N) \ (b ∩ X) := by
    rw [hNX]
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    have hdis : t ∈ X → t ∉ T := fun hx => M.X_not_selector hx
    by_cases hb' : t ∈ b <;> by_cases hT' : t ∈ T <;>
      by_cases hY' : t ∈ Y <;> by_cases hX' : t ∈ X <;>
      simp_all
  rw [hsdiff, hT] at h1
  rw [hN] at h2
  change (b ∩ X).card = (b ∩ Y).card
  omega

def FullCubeModel.restrict (M : FullCubeModel A) (b : Finset α) :
    Finset α × Finset α := (b ∩ M.selector, b ∩ M.rest)

theorem eq_of_card_eq_erase_eq {s t : Finset α} (i : α)
    (hc : s.card = t.card) (he : s.erase i = t.erase i) : s = t := by
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t
  · rw [← Finset.insert_erase hs, ← Finset.insert_erase ht, he]
  · have h1 := Finset.card_erase_of_mem hs
    have h2 := congrArg Finset.card he
    rw [Finset.erase_eq_of_notMem ht] at h2
    have hp := Finset.card_pos.mpr (⟨i, hs⟩ : s.Nonempty)
    omega
  · have h1 := Finset.card_erase_of_mem ht
    have h2 := congrArg Finset.card he
    rw [Finset.erase_eq_of_notMem hs] at h2
    have hp := Finset.card_pos.mpr (⟨i, ht⟩ : t.Nonempty)
    omega
  · simpa [Finset.erase_eq_of_notMem hs, Finset.erase_eq_of_notMem ht] using he

theorem FullCubeModel.restrict_injective (M : FullCubeModel A) (h : ExactCross l A B) :
    Set.InjOn M.restrict (B : Set (Finset α)) := by
  intro b hb b' hb' he
  have hT := congrArg Prod.fst he
  have hR := congrArg Prod.snd he
  change b ∩ M.selector = b' ∩ M.selector at hT
  change b ∩ M.rest = b' ∩ M.rest at hR
  have hTmem : ∀ t ∈ M.selector, t ∈ b ↔ t ∈ b' := by
    intro t ht
    have hh := Finset.ext_iff.mp hT t
    simpa [Finset.mem_inter, ht] using hh
  have hRmem : ∀ t ∈ M.rest, t ∈ b ↔ t ∈ b' := by
    intro t ht
    have hh := Finset.ext_iff.mp hR t
    simpa [Finset.mem_inter, ht] using hh
  ext t
  by_cases htT : t ∈ M.selector
  · exact hTmem t htT
  by_cases htP : t ∈ M.pivotSet
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp htP
    have hYeq : b ∩ M.Y i = b' ∩ M.Y i := by
      ext z
      by_cases hz : z ∈ M.Y i
      · simpa [hz] using hTmem z (M.Y_subset_selector i hz)
      · simp [hz]
    have hc : (b ∩ M.X i).card = (b' ∩ M.X i).card := by
      rw [M.match_count h hb i, M.match_count h hb' i, hYeq]
    have he' : (b ∩ M.X i).erase (M.pivot i) =
        (b' ∩ M.X i).erase (M.pivot i) := by
      ext z
      by_cases hz : z = M.pivot i
      · subst z; simp
      by_cases hzX : z ∈ M.X i
      · have hzR := M.X_sdiff_pivot_subset_rest i
          (Finset.mem_sdiff.mpr ⟨hzX, by simp [hz]⟩)
        have hh := hRmem z hzR
        simp [Finset.mem_erase, hz, hzX, hh]
      · simp [Finset.mem_erase, hz, hzX]
    have hXeq := eq_of_card_eq_erase_eq (M.pivot i) hc he'
    have hh := Finset.ext_iff.mp hXeq (M.pivot i)
    simpa [M.pivot_mem_X i] using hh
  · have htR : t ∈ M.rest := by
      simp [FullCubeModel.rest, htT, htP]
    exact hRmem t htR

def FullCubeModel.selectorPairs (M : FullCubeModel A) (l : ℕ) :
    Finset (Finset α × Finset α) :=
  (M.selector.powersetCard l).product M.rest.powerset

theorem FullCubeModel.restrict_mem_pairs (M : FullCubeModel A) (h : ExactCross l A B)
    {b : Finset α} (hb : b ∈ B) : M.restrict b ∈ M.selectorPairs l := by
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, M.selector_count h hb⟩
  · exact Finset.mem_powerset.mpr Finset.inter_subset_right

theorem FullCubeModel.card_le_pairs (M : FullCubeModel A) (h : ExactCross l A B) :
    B.card ≤ (M.selectorPairs l).card := by
  rw [← Finset.card_image_of_injOn (M.restrict_injective h)]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
  exact M.restrict_mem_pairs h hb

theorem FullCubeModel.restrict_surjective_of_card_eq (M : FullCubeModel A)
    (h : ExactCross l A B) (hcard : B.card = (M.selectorPairs l).card) :
    ∀ q ∈ M.selectorPairs l, ∃ b ∈ B, M.restrict b = q := by
  have hsub : B.image M.restrict ⊆ M.selectorPairs l := by
    intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact M.restrict_mem_pairs h hb
  have he : B.image M.restrict = M.selectorPairs l := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn (M.restrict_injective h), hcard]
  intro q hq
  rw [← he] at hq
  exact Finset.mem_image.mp hq

end
end ACZ

#print axioms ACZ.FullCubeModel.match_count
#print axioms ACZ.FullCubeModel.restrict_injective
#print axioms ACZ.FullCubeModel.restrict_surjective_of_card_eq
