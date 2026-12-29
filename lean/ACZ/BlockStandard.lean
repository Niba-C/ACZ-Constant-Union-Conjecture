import ACZ.BlockStandardGeometry

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

@[simp] theorem FullCubeModel.modelMem_iff (M : FullCubeModel A)
    (s : Finset (Fin M.d)) (t : α) :
    t∈modeledSet M.kind s ↔ kindVal (M.kind t) s=1 := by
  simp only [modeledSet,Finset.mem_filter,Finset.mem_univ,true_and]

theorem FullCubeModel.std_pos_core_or_free (M : FullCubeModel A)
    (hstd:M.StandardSizes) {t : α} {i : Fin M.d} (ht:M.kind t=.pos i) :
    t∈M.stdBlocks.biUnion id ∪ M.freePos := by
  by_cases hy:M.Y i=∅
  · exact Finset.mem_union_right _ ((M.mem_freePos t).mpr ⟨i,ht,hy⟩)
  · exact Finset.mem_union_left _ ((M.stdBlock_core_iff t).mpr
      (Or.inr ⟨i,Finset.nonempty_iff_ne_empty.mpr hy,M.kind_X_eq_pivot hstd ht⟩))

theorem FullCubeModel.std_mem_A (M : FullCubeModel A) (hstd:M.StandardSizes)
    (a : Finset α) :
    a∈A ↔ a⊆M.stdBlocks.biUnion id ∪ M.freePos ∧
      ∀ S∈M.stdBlocks,(a∩S).card=1 := by
  constructor
  · intro ha
    rw [M.members] at ha
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    constructor
    · intro t ht
      cases hk:M.kind t with
      | zero => simp [M.modelMem_iff,kindVal,hk] at ht
      | one => exact Finset.mem_union_left _ ((M.stdBlock_core_iff t).mpr
          (Or.inl ((M.mem_selector_iff t).mpr (Or.inl hk))))
      | pos i => exact M.std_pos_core_or_free hstd hk
      | neg i => exact Finset.mem_union_left _ ((M.stdBlock_core_iff t).mpr
          (Or.inl ((M.mem_selector_iff t).mpr (Or.inr ⟨i,hk⟩))))
    · intro S hS
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
      rcases (M.mem_selector_iff t).mp ht with hk|⟨i,hk⟩
      · rw [show M.blockAt t={t} by simp [FullCubeModel.blockAt,hk]]
        apply mem_inter_singleton_iff_card.mpr
        simp [M.modelMem_iff,kindVal,hk]
      · have hn:t≠M.pivot i := by
          intro h; rw [h,M.pivot_kind] at hk; cases hk
        rw [show M.blockAt t={t,M.pivot i} by simp [FullCubeModel.blockAt,hk]]
        apply (inter_pair_card_one hn).mpr
        by_cases hi:i∈s <;> simp [M.modelMem_iff,kindVal,hk,M.pivot_kind,hi]
  · rintro ⟨ha,hone⟩
    let s : Finset (Fin M.d) := Finset.univ.filter fun i=>M.pivot i∈a
    have hs : ∀ i,i∈s↔M.pivot i∈a := by intro i; simp [s]
    have he : modeledSet M.kind s=a := by
      ext t
      cases hk:M.kind t with
      | zero =>
        have hz := (M.mem_zeroCoords t).mpr hk
        obtain ⟨hdis,hcf,hcz,_⟩ := M.stdPartition hstd
        have hn:t∉a := by
          intro ht
          rcases Finset.mem_union.mp (ha ht) with hc|hf
          · exact Finset.disjoint_left.mp hcz hc hz
          · exact Finset.disjoint_left.mp hdis hf hz
        simp [M.modelMem_iff,kindVal,hk,hn]
      | one =>
        have hS : M.blockAt t∈M.stdBlocks := Finset.mem_image.mpr
          ⟨t,(M.mem_selector_iff t).mpr (Or.inl hk),rfl⟩
        have hc := hone _ hS
        rw [show M.blockAt t={t} by simp [FullCubeModel.blockAt,hk]] at hc
        simp [M.modelMem_iff,kindVal,hk,mem_inter_singleton_iff_card.mp hc]
      | pos i =>
        have ht := M.kind_X_eq_pivot hstd hk
        by_cases hi:i∈s
        · have hh := (hs i).mp hi
          rw [←ht] at hh
          simp [M.modelMem_iff,kindVal,hk,hi,hh]
        · have hh : M.pivot i∉a := fun h=>hi ((hs i).mpr h)
          rw [←ht] at hh
          simp [M.modelMem_iff,kindVal,hk,hi,hh]
      | neg i =>
        have hS : M.blockAt t∈M.stdBlocks := Finset.mem_image.mpr
          ⟨t,(M.mem_selector_iff t).mpr (Or.inr ⟨i,hk⟩),rfl⟩
        have hc := hone _ hS
        rw [show M.blockAt t={t,M.pivot i} by simp [FullCubeModel.blockAt,hk]] at hc
        have hn:t≠M.pivot i := by
          intro h; rw [h,M.pivot_kind] at hk; cases hk
        have hp := (inter_pair_card_one hn).mp hc
        by_cases hi:i∈s
        · have hh := (hs i).mp hi
          have hnt:t∉a := by tauto
          simp [M.modelMem_iff,kindVal,hk,hi,hnt]
        · have hh : M.pivot i∉a := fun h=>hi ((hs i).mpr h)
          have ht:t∈a := by tauto
          simp [M.modelMem_iff,kindVal,hk,hi,ht]
    rw [←he]
    exact M.model_mem s

theorem singleton_inter_card_eq (b : Finset α) (t u : α) :
    (b∩{t}).card=(b∩{u}).card ↔ (t∈b↔u∈b) := by
  have h1 : (b∩{t}).card=1↔t∈b := mem_inter_singleton_iff_card
  have h2 : (b∩{u}).card=1↔u∈b := mem_inter_singleton_iff_card
  have ht : (b∩{t}).card≤1 := by simpa using
    (Finset.card_le_card (Finset.inter_subset_right : b∩{t}⊆({t}:Finset α)))
  have hu : (b∩{u}).card≤1 := by simpa using
    (Finset.card_le_card (Finset.inter_subset_right : b∩{u}⊆({u}:Finset α)))
  constructor
  · intro h
    rw [←h1,←h2,h]
  · intro h
    by_cases hmem:t∈b
    · rw [h1.mpr hmem,h2.mpr (h.mp hmem)]
    · have hn1:(b∩{t}).card≠1 := fun hc=>hmem (h1.mp hc)
      have hn2:(b∩{u}).card≠1 := fun hc=>hmem (h.mpr (h2.mp hc))
      omega

theorem FullCubeModel.std_whole_count (M : FullCubeModel A) (b : Finset α)
    (hwhole:∀ S∈M.stdBlocks,Disjoint b S∨S⊆b) :
    (M.stdBlocks.filter fun S=>S⊆b).card=(b∩M.selector).card := by
  have he : M.stdBlocks.filter (fun S=>S⊆b) =
      (b∩M.selector).image M.blockAt := by
    ext S
    constructor
    · intro hS
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hS
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨t,Finset.mem_inter.mpr
        ⟨hs ((M.mem_blockAt_iff t t).mpr (Or.inl rfl)),ht⟩,rfl⟩
    · intro hS
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hb,hsel⟩ := Finset.mem_inter.mp ht
      have hm : M.blockAt t∈M.stdBlocks := Finset.mem_image.mpr ⟨t,hsel,rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨hm,?_⟩
      rcases hwhole _ hm with hd|hs
      · exact (Finset.disjoint_left.mp hd hb ((M.mem_blockAt_iff t t).mpr (Or.inl rfl))).elim
      · exact hs
  rw [he,Finset.card_image_of_injOn]
  intro t ht u hu h
  exact M.blockAt_injOn (Finset.mem_inter.mp ht).2 (Finset.mem_inter.mp hu).2 h

theorem FullCubeModel.std_mem_matching (M : FullCubeModel A) (hstd:M.StandardSizes)
    (l : ℕ) (b : Finset α) :
    b∈M.matchingFamily l ↔ b⊆M.stdBlocks.biUnion id ∪ M.zeroCoords ∧
      (∀ S∈M.stdBlocks,Disjoint b S∨S⊆b) ∧
      (M.stdBlocks.filter fun S=>S⊆b).card=l := by
  have hx : ∀ i,M.X i={M.pivot i} := fun i=>
    singleton_eq_of_card_one (hstd i).1 (M.pivot_mem_X i)
  constructor
  · intro hb
    obtain ⟨hsel,hmatch⟩ := (M.mem_matchingFamily l b).mp hb
    have hwhole : ∀ S∈M.stdBlocks,Disjoint b S∨S⊆b := by
      intro S hS
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
      rcases (M.mem_selector_iff t).mp ht with hk|⟨i,hk⟩
      · rw [show M.blockAt t={t} by simp [FullCubeModel.blockAt,hk]]
        exact whole_singleton b t
      · rw [show M.blockAt t={t,M.pivot i} by simp [FullCubeModel.blockAt,hk]]
        apply whole_pair_iff.mpr
        have hh := hmatch i
        rw [hx i,M.Y_eq_singleton_of_mem hstd ((M.mem_Y i t).mpr hk)] at hh
        exact ((singleton_inter_card_eq b _ _).mp hh).symm
    refine ⟨?_,hwhole,(M.std_whole_count b hwhole).trans hsel⟩
    intro t ht
    cases hk:M.kind t with
    | zero => exact Finset.mem_union_right _ ((M.mem_zeroCoords t).mpr hk)
    | one => exact Finset.mem_union_left _ ((M.stdBlock_core_iff t).mpr
          (Or.inl ((M.mem_selector_iff t).mpr (Or.inl hk))))
    | neg i => exact Finset.mem_union_left _ ((M.stdBlock_core_iff t).mpr
          (Or.inl ((M.mem_selector_iff t).mpr (Or.inr ⟨i,hk⟩))))
    | pos i =>
      by_cases hy:M.Y i=∅
      · have hh := hmatch i
        rw [hx i,hy,Finset.inter_empty,Finset.card_empty] at hh
        have hm := M.kind_X_eq_pivot hstd hk
        have h1 := mem_inter_singleton_iff_card.mpr (hm ▸ ht)
        omega
      · exact Finset.mem_union_left _ ((M.stdBlock_core_iff t).mpr
          (Or.inr ⟨i,Finset.nonempty_iff_ne_empty.mpr hy,M.kind_X_eq_pivot hstd hk⟩))
  · rintro ⟨hb,hwhole,hcount⟩
    apply (M.mem_matchingFamily l b).mpr
    refine ⟨(M.std_whole_count b hwhole).symm.trans hcount,?_⟩
    intro i
    rw [hx i]
    by_cases hy:M.Y i=∅
    · rw [hy,Finset.inter_empty,Finset.card_empty]
      have hf : M.pivot i∈M.freePos := (M.mem_freePos _).mpr ⟨i,M.pivot_kind i,hy⟩
      obtain ⟨hd,hcf,hcz,_⟩ := M.stdPartition hstd
      have hn:M.pivot i∉b := by
        intro hm
        rcases Finset.mem_union.mp (hb hm) with hc|hz
        · exact Finset.disjoint_left.mp hcf hc hf
        · exact Finset.disjoint_left.mp hd hf hz
      have he : b∩{M.pivot i}=∅ := by
        ext t; simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        rintro ⟨ht,rfl⟩; exact hn ht
      rw [he,Finset.card_empty]
    · obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr hy
      rw [M.Y_eq_singleton_of_mem hstd ht]
      apply (singleton_inter_card_eq b _ _).mpr
      have hh := hwhole (M.blockAt t) (Finset.mem_image.mpr
        ⟨t,M.Y_subset_selector i ht,rfl⟩)
      rw [show M.blockAt t={t,M.pivot i} by
        simp [FullCubeModel.blockAt,(M.mem_Y i t).mp ht]] at hh
      exact (whole_pair_iff.mp hh).symm

theorem EqualityForm.blockPartition_standard (E : EqualityForm l A B)
    (hstd:E.model.StandardSizes) : Nonempty (BlockPartitionForm l A B) := by
  let M:=E.model
  obtain ⟨hFree,hCA,hCB,hGround⟩ := M.stdPartition hstd
  refine ⟨⟨M.stdBlocks,M.freePos,M.zeroCoords,?_,?_,?_,hFree,hCA,hCB,hGround,
    M.std_mem_A hstd,?_⟩⟩
  · rw [M.stdBlocks_card]
    exact E.selector_size
  · exact fun S hS=>M.stdBlock_size hS
  · exact fun S hS T hT hne=>M.stdBlock_disjoint hstd hS hT hne
  · intro b
    rw [E.complete]
    exact M.std_mem_matching hstd l b

end
end ACZ

#print axioms ACZ.FullCubeModel.std_mem_A
#print axioms ACZ.FullCubeModel.std_mem_matching
#print axioms ACZ.EqualityForm.blockPartition_standard

