import ACZ.EqualityBlocks

namespace ACZ

open scoped BigOperators
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

def FullCubeModel.matchingFamily (M : FullCubeModel A) (l : ℕ) :
    Finset (Finset α) :=
  Finset.univ.filter fun b =>
    (b ∩ M.selector).card = l ∧ ∀ i, (b ∩ M.X i).card = (b ∩ M.Y i).card

theorem FullCubeModel.mem_matchingFamily (M : FullCubeModel A) (l : ℕ) (b : Finset α) :
    b ∈ M.matchingFamily l ↔
      (b ∩ M.selector).card = l ∧ ∀ i, (b ∩ M.X i).card = (b ∩ M.Y i).card := by
  simp [FullCubeModel.matchingFamily]

theorem FullCubeModel.model_insert (M : FullCubeModel A) (s : Finset (Fin M.d))
    (i : Fin M.d) :
    modeledSet M.kind (insert i s) = (modeledSet M.kind s \ M.Y i) ∪ M.X i := by
  ext t
  simp only [modeledSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_union, M.mem_X, M.mem_Y]
  cases hk : M.kind t with
  | zero => simp [kindVal]
  | one => simp [kindVal]
  | pos j =>
    by_cases hj : j = i <;> simp [kindVal, hj, Finset.mem_insert]
  | neg j =>
    by_cases hj : j = i <;> simp [kindVal, hj, Finset.mem_insert]

theorem FullCubeModel.Y_subset_model (M : FullCubeModel A)
    {s : Finset (Fin M.d)} {i : Fin M.d} (hi : i ∉ s) :
    M.Y i ⊆ modeledSet M.kind s := by
  intro t ht
  have hk := (M.mem_Y i t).mp ht
  simp only [modeledSet, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [kindVal, hk, hi]

theorem FullCubeModel.X_not_model (M : FullCubeModel A)
    {s : Finset (Fin M.d)} {i : Fin M.d} (hi : i ∉ s)
    {t : α} (ht : t ∈ M.X i) : t ∉ modeledSet M.kind s := by
  have hk := (M.mem_X i t).mp ht
  simp only [modeledSet, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [kindVal, hk, hi]

theorem FullCubeModel.matching_model_count (M : FullCubeModel A)
    {b : Finset α} (hb : b ∈ M.matchingFamily l) :
    ∀ s : Finset (Fin M.d), (b ∩ modeledSet M.kind s).card = l := by
  obtain ⟨hT, hMatch⟩ := (M.mem_matchingFamily l b).mp hb
  intro s
  induction s using Finset.induction_on with
  | empty => exact hT
  | @insert i s hi ih =>
    let T := modeledSet M.kind s
    let X := M.X i
    let Y := M.Y i
    let N := modeledSet M.kind (insert i s)
    have hY : Y ⊆ T := M.Y_subset_model hi
    have hNX : N = (T \ Y) ∪ X := M.model_insert s i
    have hX : X ⊆ N := by rw [hNX]; exact Finset.subset_union_right
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_inter (Finset.Subset.refl b) hY)
    have h2 := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_inter (Finset.Subset.refl b) hX)
    have hsdiff : (b ∩ T) \ (b ∩ Y) = (b ∩ N) \ (b ∩ X) := by
      rw [hNX]
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      have hdis : t ∈ X → t ∉ T := fun hx => M.X_not_model hi hx
      by_cases hb' : t ∈ b <;> by_cases hT' : t ∈ T <;>
        by_cases hY' : t ∈ Y <;> by_cases hX' : t ∈ X <;>
        simp_all
    have hmatch := hMatch i
    change (b ∩ X).card = (b ∩ Y).card at hmatch
    change (b ∩ T).card = l at ih
    change (b ∩ N).card = l
    rw [hsdiff, ih] at h1
    omega

theorem FullCubeModel.exactCross_matching (M : FullCubeModel A) (l : ℕ) :
    ExactCross l A (M.matchingFamily l) := by
  intro a ha b hb
  have ha' : a ∈ modeledFamily M.kind :=
    Eq.mp (congrArg (fun D : Finset (Finset α) => a ∈ D) M.members) ha
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha'
  rw [Finset.inter_comm]
  exact M.matching_model_count hb s

theorem FullCubeModel.subset_matching (M : FullCubeModel A) (h : ExactCross l A B) :
    B ⊆ M.matchingFamily l := by
  intro b hb
  exact (M.mem_matchingFamily l b).mpr
    ⟨M.selector_count h hb, fun i => M.match_count h hb i⟩

theorem FullCubeModel.eq_matching_of_pair_card (M : FullCubeModel A)
    (h : ExactCross l A B) (hcard : B.card = (M.selectorPairs l).card) :
    B = M.matchingFamily l := by
  have hsub := M.subset_matching h
  apply Finset.Subset.antisymm hsub
  intro b hb
  have hp := M.restrict_mem_pairs (M.exactCross_matching l) hb
  obtain ⟨b', hb', he⟩ := M.restrict_surjective_of_card_eq h hcard _ hp
  have he' := M.restrict_injective (M.exactCross_matching l) (hsub hb') hb he
  exact he' ▸ hb'

end
end ACZ

#print axioms ACZ.FullCubeModel.exactCross_matching
#print axioms ACZ.FullCubeModel.eq_matching_of_pair_card
