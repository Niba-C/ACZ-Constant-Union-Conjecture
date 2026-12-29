import ACZ.BlockPartitionDefs

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

def FullCubeModel.zeroCoords (M : FullCubeModel A) : Finset α :=
  Finset.univ.filter fun t=>M.kind t=.zero

def FullCubeModel.freePos (M : FullCubeModel A) : Finset α :=
  Finset.univ.filter fun t=>∃ i, M.kind t=.pos i ∧ M.Y i=∅

def FullCubeModel.blockAt (M : FullCubeModel A) (t : α) : Finset α :=
  match M.kind t with
  | .neg i => {t,M.pivot i}
  | _ => {t}

def FullCubeModel.stdBlocks (M : FullCubeModel A) : Finset (Finset α) :=
  M.selector.image M.blockAt

@[simp] theorem FullCubeModel.mem_zeroCoords (M : FullCubeModel A) (t : α) :
    t∈M.zeroCoords ↔ M.kind t=.zero := by simp [FullCubeModel.zeroCoords]

@[simp] theorem FullCubeModel.mem_freePos (M : FullCubeModel A) (t : α) :
    t∈M.freePos ↔ ∃ i, M.kind t=.pos i ∧ M.Y i=∅ := by
  simp [FullCubeModel.freePos]

theorem FullCubeModel.mem_selector_iff (M : FullCubeModel A) (t : α) :
    t∈M.selector ↔ M.kind t=.one ∨ ∃ i,M.kind t=.neg i := by
  cases h:M.kind t <;> simp [FullCubeModel.selector,modeledSet,kindVal,h]

theorem FullCubeModel.mem_blockAt_iff (M : FullCubeModel A) (t v : α) :
    v∈M.blockAt t ↔ v=t ∨ ∃ i,M.kind t=.neg i ∧ v=M.pivot i := by
  cases h:M.kind t <;> simp [FullCubeModel.blockAt,h,or_comm]

theorem FullCubeModel.blockAt_inter_selector (M : FullCubeModel A)
    {t : α} (ht:t∈M.selector) : M.blockAt t ∩ M.selector={t} := by
  ext v
  simp only [Finset.mem_inter,M.mem_blockAt_iff,Finset.mem_singleton]
  constructor
  · rintro ⟨h|⟨i,hi,hv⟩,hs⟩
    · exact h
    · subst v
      exact (M.X_not_selector (M.pivot_mem_X i) hs).elim
  · rintro rfl
    exact ⟨Or.inl rfl,ht⟩

theorem FullCubeModel.blockAt_injOn (M : FullCubeModel A) :
    Set.InjOn M.blockAt (↑M.selector : Set α) := by
  intro t ht u hu h
  have he := congrArg (fun S:Finset α=>S∩M.selector) h
  rw [M.blockAt_inter_selector ht,M.blockAt_inter_selector hu] at he
  exact Finset.singleton_inj.mp he

theorem FullCubeModel.stdBlocks_card (M : FullCubeModel A) :
    M.stdBlocks.card=M.selector.card := Finset.card_image_of_injOn M.blockAt_injOn

theorem FullCubeModel.stdBlock_size (M : FullCubeModel A)
    {S : Finset α} (hS:S∈M.stdBlocks) : S.card=1∨S.card=2 := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
  rcases (M.mem_selector_iff t).mp ht with h|⟨i,hi⟩
  · left; simp [FullCubeModel.blockAt,h]
  · right
    have hn : t≠M.pivot i := by
      intro he
      rw [he,M.pivot_kind] at hi
      cases hi
    simp [FullCubeModel.blockAt,hi,hn]

theorem FullCubeModel.kind_X_eq_pivot (M : FullCubeModel A) (hstd:M.StandardSizes)
    {i : Fin M.d} {t : α} (ht:M.kind t=.pos i) : t=M.pivot i := by
  have h := singleton_eq_of_card_one (hstd i).1 (M.pivot_mem_X i)
  have hm := (M.mem_X i t).mpr ht
  rw [h,Finset.mem_singleton] at hm
  exact hm

theorem FullCubeModel.Y_eq_singleton_of_mem (M : FullCubeModel A) (hstd:M.StandardSizes)
    {i : Fin M.d} {t : α} (ht:t∈M.Y i) : M.Y i={t} := by
  apply singleton_eq_of_card_one
  · have hp := Finset.card_pos.mpr (⟨t,ht⟩ : (M.Y i).Nonempty)
    have h := (hstd i).2
    omega
  · exact ht

theorem FullCubeModel.stdBlock_disjoint (M : FullCubeModel A) (hstd:M.StandardSizes)
    {S T : Finset α} (hS:S∈M.stdBlocks) (hT:T∈M.stdBlocks) (hne:S≠T) :
    Disjoint S T := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hT
  apply Finset.disjoint_left.mpr
  intro v hv hw
  apply hne
  rcases (M.mem_blockAt_iff t v).mp hv with he|⟨i,hi,he⟩ <;>
    rcases (M.mem_blockAt_iff u v).mp hw with hf|⟨j,hj,hf⟩
  · rw [←he,←hf]
  · have hs : v∈M.selector := he.symm ▸ ht
    rw [hf] at hs
    exact (M.X_not_selector (M.pivot_mem_X j) hs).elim
  · have hs : v∈M.selector := hf.symm ▸ hu
    rw [he] at hs
    exact (M.X_not_selector (M.pivot_mem_X i) hs).elim
  · have hij := M.pivot.injective (he.symm.trans hf)
    subst j
    have hY := M.Y_eq_singleton_of_mem hstd ((M.mem_Y i t).mpr hi)
    have hm := (M.mem_Y i u).mpr hj
    rw [hY,Finset.mem_singleton] at hm
    rw [hm]

theorem FullCubeModel.stdBlock_core_iff (M : FullCubeModel A) (t : α) :
    t∈M.stdBlocks.biUnion id ↔
      t∈M.selector ∨ ∃ i, (M.Y i).Nonempty ∧ t=M.pivot i := by
  constructor
  · intro ht
    obtain ⟨S,hS,hv⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hS
    rcases (M.mem_blockAt_iff u t).mp hv with rfl|⟨i,hi,he⟩
    · exact Or.inl hu
    · exact Or.inr ⟨i,⟨u,(M.mem_Y i u).mpr hi⟩,he⟩
  · rintro (ht|⟨i,⟨u,hu⟩,rfl⟩)
    · exact Finset.mem_biUnion.mpr ⟨M.blockAt t,
        Finset.mem_image.mpr ⟨t,ht,rfl⟩,(M.mem_blockAt_iff t t).mpr (Or.inl rfl)⟩
    · exact Finset.mem_biUnion.mpr ⟨M.blockAt u,
        Finset.mem_image.mpr ⟨u,M.Y_subset_selector i hu,rfl⟩,
        (M.mem_blockAt_iff u (M.pivot i)).mpr
          (Or.inr ⟨i,(M.mem_Y i u).mp hu,rfl⟩)⟩

theorem FullCubeModel.stdPartition (M : FullCubeModel A) (hstd:M.StandardSizes) :
    Disjoint M.freePos M.zeroCoords ∧
    Disjoint (M.stdBlocks.biUnion id) M.freePos ∧
    Disjoint (M.stdBlocks.biUnion id) M.zeroCoords ∧
    M.stdBlocks.biUnion id ∪ M.freePos ∪ M.zeroCoords=Finset.univ := by
  refine ⟨?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro t ht hz
    obtain ⟨i,hi,_⟩ := (M.mem_freePos t).mp ht
    rw [(M.mem_zeroCoords t).mp hz] at hi
    cases hi
  · apply Finset.disjoint_left.mpr
    intro t ht hf
    obtain ⟨i,hi,hY⟩ := (M.mem_freePos t).mp hf
    rcases (M.stdBlock_core_iff t).mp ht with hs|⟨j,hj,he⟩
    · exact M.X_not_selector ((M.mem_X i t).mpr hi) hs
    · rw [he,M.pivot_kind] at hi
      have hji := CoordKind.pos.inj hi
      subst j
      rw [hY] at hj
      exact hj.ne_empty rfl
  · apply Finset.disjoint_left.mpr
    intro t ht hz
    have hz' := (M.mem_zeroCoords t).mp hz
    rcases (M.stdBlock_core_iff t).mp ht with hs|⟨j,hj,he⟩
    · rcases (M.mem_selector_iff t).mp hs with hs|⟨i,hs⟩ <;> rw [hz'] at hs <;> cases hs
    · rw [he,M.pivot_kind] at hz'
      cases hz'
  · ext t
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    cases hk:M.kind t with
    | zero => exact Or.inr ((M.mem_zeroCoords t).mpr hk)
    | one => exact Or.inl (Or.inl ((M.stdBlock_core_iff t).mpr
        (Or.inl ((M.mem_selector_iff t).mpr (Or.inl hk)))))
    | pos i =>
      by_cases hy:M.Y i=∅
      · exact Or.inl (Or.inr ((M.mem_freePos t).mpr ⟨i,hk,hy⟩))
      · exact Or.inl (Or.inl ((M.stdBlock_core_iff t).mpr
          (Or.inr ⟨i,Finset.nonempty_iff_ne_empty.mpr hy,M.kind_X_eq_pivot hstd hk⟩)))
    | neg i => exact Or.inl (Or.inl ((M.stdBlock_core_iff t).mpr
        (Or.inl ((M.mem_selector_iff t).mpr (Or.inr ⟨i,hk⟩)))))

end
end ACZ

#print axioms ACZ.FullCubeModel.stdBlocks_card
#print axioms ACZ.FullCubeModel.stdBlock_disjoint
#print axioms ACZ.FullCubeModel.stdPartition

