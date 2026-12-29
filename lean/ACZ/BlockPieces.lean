import ACZ.BlockPartitionDefs

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

def BlockPartitionForm.stitch (E : BlockPartitionForm l A B)
    (Z : Finset α) (f : Finset α→Finset α) : Finset α :=
  E.blocks.biUnion f ∪ Z

theorem BlockPartitionForm.stitch_subset (E : BlockPartitionForm l A B)
    {Z F : Finset α} (hZ:Z⊆F) {f : Finset α→Finset α}
    (hf:∀ S∈E.blocks,f S⊆S) :
    E.stitch Z f⊆E.blocks.biUnion id ∪ F := by
  intro t ht
  rcases Finset.mem_union.mp ht with hu|hz
  · obtain ⟨S,hS,htS⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_union_left _ ((E.mem_core t).mpr ⟨S,hS,hf S hS htS⟩)
  · exact Finset.mem_union_right _ (hZ hz)

theorem BlockPartitionForm.stitch_inter_block (E : BlockPartitionForm l A B)
    {Z F T : Finset α} (hZ:Z⊆F) (hd:Disjoint (E.blocks.biUnion id) F)
    {f : Finset α→Finset α} (hf:∀ S∈E.blocks,f S⊆S) (hT:T∈E.blocks) :
    E.stitch Z f ∩ T=f T := by
  ext t
  constructor
  · intro ht
    obtain ⟨hu,htT⟩ := Finset.mem_inter.mp ht
    rcases Finset.mem_union.mp hu with hp|hz
    · obtain ⟨S,hS,htS⟩ := Finset.mem_biUnion.mp hp
      have he := E.mem_block_unique hS hT (hf S hS htS) htT
      rwa [he] at htS
    · exact (Finset.disjoint_left.mp hd (E.block_subset_core hT htT) (hZ hz)).elim
  · intro ht
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨T,hT,ht⟩),hf T hT ht⟩

theorem BlockPartitionForm.stitch_inter_free (E : BlockPartitionForm l A B)
    {Z F : Finset α} (hZ:Z⊆F) (hd:Disjoint (E.blocks.biUnion id) F)
    {f : Finset α→Finset α} (hf:∀ S∈E.blocks,f S⊆S) :
    E.stitch Z f∩F=Z := by
  ext t
  constructor
  · intro ht
    obtain ⟨hu,htF⟩ := Finset.mem_inter.mp ht
    rcases Finset.mem_union.mp hu with hp|hz
    · obtain ⟨S,hS,htS⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.disjoint_left.mp hd (E.block_subset_core hS (hf S hS htS)) htF).elim
    · exact hz
  · intro ht
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ht,hZ ht⟩

theorem BlockPartitionForm.stitch_roundtrip (E : BlockPartitionForm l A B)
    {F x : Finset α} (hx:x⊆E.blocks.biUnion id∪F) :
    E.stitch (x∩F) (fun S=>x∩S)=x := by
  ext t
  constructor
  · intro ht
    rcases Finset.mem_union.mp ht with hu|hf
    · obtain ⟨S,hS,htS⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_inter.mp htS).1
    · exact (Finset.mem_inter.mp hf).1
  · intro ht
    rcases Finset.mem_union.mp (hx ht) with hc|hf
    · obtain ⟨S,hS,htS⟩ := (E.mem_core t).mp hc
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨S,hS,Finset.mem_inter.mpr ⟨ht,htS⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ht,hf⟩)

def BlockPartitionForm.doubleBlocks (E : BlockPartitionForm l A B) :
    Finset (Finset α) := E.blocks.filter fun S=>S.card=2

def blockHead (S : Finset α) : Finset α :=
  if h:S.Nonempty then {h.choose} else ∅

theorem blockHead_subset (S : Finset α) : blockHead S⊆S := by
  unfold blockHead
  split_ifs with h
  · simpa using h.choose_spec
  · exact Finset.empty_subset _

theorem blockHead_card {S : Finset α} (hS:S.Nonempty) : (blockHead S).card=1 := by
  simp [blockHead,hS]

theorem blockHead_disjoint_sdiff (S : Finset α) : Disjoint (blockHead S) (S\blockHead S) := by
  apply Finset.disjoint_left.mpr
  intro t ht hu
  exact (Finset.mem_sdiff.mp hu).2 ht

def blockChoice (S : Finset α) (L : Finset (Finset α)) : Finset α :=
  if S.card=1 then S else if S∈L then blockHead S else S\blockHead S

theorem blockChoice_subset (S : Finset α) (L : Finset (Finset α)) :
    blockChoice S L⊆S := by
  unfold blockChoice
  split_ifs
  · exact fun _ h=>h
  · exact blockHead_subset S
  · exact Finset.sdiff_subset

theorem blockChoice_card {S : Finset α} (L : Finset (Finset α))
    (hS:S.card=1∨S.card=2) : (blockChoice S L).card=1 := by
  rcases hS with h|h
  · simp [blockChoice,h]
  · have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    have hh := blockHead_card hn
    by_cases hL:S∈L
    · simp [blockChoice,h,hL,hh]
    · simp only [blockChoice,h,show (2:ℕ)≠1 by omega,if_false,hL]
      rw [Finset.card_sdiff_of_subset (blockHead_subset S),h,hh]

theorem blockChoice_head_iff {S : Finset α} (L : Finset (Finset α))
    (hS:S.card=2) : blockHead S⊆blockChoice S L ↔ S∈L := by
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hL:S∈L
  · simp [blockChoice,hS,hL]
  · have hH : (blockHead S).Nonempty := Finset.card_pos.mp (by rw [blockHead_card hn];omega)
    have hnot : ¬blockHead S⊆S\blockHead S := by
      intro h
      obtain ⟨t,ht⟩ := hH
      exact (Finset.mem_sdiff.mp (h ht)).2 ht
    simp [blockChoice,hS,hL,hnot]

theorem blockChoice_of_inter_card {S a : Finset α} (L : Finset (Finset α))
    (hS:S.card=1∨S.card=2) (ha:(a∩S).card=1)
    (hL:S.card=2→(S∈L↔blockHead S⊆a)) : a∩S=blockChoice S L := by
  rcases hS with h|h
  · simp only [blockChoice,h,if_true]
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    omega
  · have hn:S.Nonempty := Finset.card_pos.mp (by omega)
    have hh := blockHead_card hn
    by_cases hmem:S∈L
    · simp [blockChoice,h,hmem]
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        exact Finset.mem_inter.mpr ⟨(hL h).mp hmem ht,blockHead_subset S ht⟩
      · omega
    · simp only [blockChoice,h,show (2:ℕ)≠1 by omega,if_false,hmem]
      have hnsub : ¬blockHead S⊆a := fun hsub=>hmem ((hL h).mpr hsub)
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨hta,htS⟩ := Finset.mem_inter.mp ht
        refine Finset.mem_sdiff.mpr ⟨htS,?_⟩
        intro htH
        apply hnsub
        rw [singleton_eq_of_card_one hh htH]
        simpa using hta
      · rw [Finset.card_sdiff_of_subset (blockHead_subset S),h,hh,ha]

theorem BlockPartitionForm.card_ground (E : BlockPartitionForm l A B) :
    Fintype.card α=E.blocks.card+E.doubleBlocks.card+E.freeA.card+E.freeB.card := by
  have hdis : (↑E.blocks : Set (Finset α)).PairwiseDisjoint id := by
    intro S hS T hT hne
    exact E.block_disjoint S hS T hT hne
  have hcard : (E.blocks.biUnion id).card=E.blocks.card+E.doubleBlocks.card := by
    rw [Finset.card_biUnion hdis]
    calc
      ∑ S∈E.blocks,(id S).card = ∑ S∈E.blocks,(1+(if S.card=2 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro S hS
        rcases E.block_size S hS with h|h <;> simp [h]
      _ = E.blocks.card+E.doubleBlocks.card := by
        rw [Finset.sum_add_distrib]
        simp [BlockPartitionForm.doubleBlocks,Finset.sum_filter]
  have hdu : Disjoint (E.blocks.biUnion id ∪ E.freeA) E.freeB := by
    apply Finset.disjoint_left.mpr
    intro t ht hb
    rcases Finset.mem_union.mp ht with hc|ha
    · exact Finset.disjoint_left.mp E.core_freeB hc hb
    · exact Finset.disjoint_left.mp E.free_disjoint ha hb
  have hg := congrArg Finset.card E.ground
  rw [Finset.card_union_of_disjoint hdu,Finset.card_union_of_disjoint E.core_freeA,
    Finset.card_univ,hcard] at hg
  exact hg.symm

end
end ACZ

#print axioms ACZ.BlockPartitionForm.stitch_inter_block
#print axioms ACZ.blockChoice_of_inter_card
#print axioms ACZ.BlockPartitionForm.card_ground

