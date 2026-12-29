import ACZ.BlockLiteral

namespace ACZ

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

/-- At n=2l-1 the block description itself forces the dense canonical
    pair, not just an equivalent numerical extremum. -/
theorem BlockPartitionForm.boundary_degenerates (E : BlockPartitionForm l A B)
    (hl:0<l) (hn:Fintype.card α=2*l-1) :
    E.blocks=Finset.univ.image (fun t:α=>({t}:Finset α)) ∧
    E.freeA=∅ ∧ E.freeB=∅ ∧
    A={(Finset.univ:Finset α)} ∧ B=(Finset.univ:Finset α).powersetCard l := by
  have hg := E.card_ground
  have hκ := E.block_count
  have hcards : E.doubleBlocks.card=0 ∧ E.freeA.card=0 ∧ E.freeB.card=0 := by
    rcases hκ with h|h <;> omega
  obtain ⟨hD,hA,hB⟩:=hcards
  have hd := Finset.card_eq_zero.mp hD
  have ha := Finset.card_eq_zero.mp hA
  have hb := Finset.card_eq_zero.mp hB
  have hCore : E.blocks.biUnion id=Finset.univ := by
    have h:=E.ground
    simpa [ha,hb] using h
  have hS1 : ∀ S∈E.blocks,S.card=1 := by
    intro S hS
    rcases E.block_size S hS with h|h
    · exact h
    · have hm : S∈E.doubleBlocks := Finset.mem_filter.mpr ⟨hS,h⟩
      rw [hd] at hm
      exact (Finset.notMem_empty _ hm).elim
  have hK : E.blocks=Finset.univ.image (fun t:α=>({t}:Finset α)) := by
    ext S
    constructor
    · intro hS
      obtain ⟨t,ht⟩:=E.block_nonempty hS
      exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,(singleton_eq_of_card_one (hS1 S hS) ht).symm⟩
    · intro hS
      obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hS
      have ht : t∈E.blocks.biUnion id := by rw [hCore];exact Finset.mem_univ _
      obtain ⟨T,hT,htT⟩:=(E.mem_core t).mp ht
      rw [singleton_eq_of_card_one (hS1 T hT) htT] at hT
      exact hT
  refine ⟨hK,ha,hb,?_,?_⟩
  · ext a
    rw [E.mem_A,Finset.mem_singleton,hCore,ha,Finset.union_empty]
    constructor
    · rintro ⟨_,hc⟩
      apply Finset.eq_univ_iff_forall.mpr
      intro t
      have hS : ({t}:Finset α)∈E.blocks:=by
        rw [hK]
        exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
      exact mem_inter_singleton_iff_card.mp (hc _ hS)
    · rintro rfl
      exact ⟨Finset.subset_univ _,fun S hS=>by simpa using hS1 S hS⟩
  · ext b
    have hFilter : E.blocks.filter (fun S=>S⊆b)=b.image (fun t:α=>({t}:Finset α)) := by
      rw [hK]
      ext S
      constructor
      · intro hS
        obtain ⟨hS,hsub⟩:=Finset.mem_filter.mp hS
        obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hS
        exact Finset.mem_image.mpr ⟨t,hsub (by simp),rfl⟩
      · intro hS
        obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,
          by simpa using ht⟩
    have hcount : (E.blocks.filter (fun S=>S⊆b)).card=b.card := by
      rw [hFilter,Finset.card_image_of_injOn]
      intro t ht u hu he
      exact Finset.singleton_inj.mp he
    rw [E.mem_B,Finset.mem_powersetCard,hCore,hb,Finset.union_empty,hcount]
    constructor
    · rintro ⟨hsub,_,hc⟩;exact ⟨hsub,hc⟩
    · rintro ⟨hsub,hc⟩
      refine ⟨hsub,?_,hc⟩
      intro S hS
      obtain ⟨t,ht⟩:=E.block_nonempty hS
      rw [singleton_eq_of_card_one (hS1 S hS) ht]
      exact whole_singleton b t

end
end ACZ

#print axioms ACZ.BlockPartitionForm.boundary_degenerates

