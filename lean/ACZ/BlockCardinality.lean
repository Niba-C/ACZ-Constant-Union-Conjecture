import ACZ.BlockPieces
import Mathlib.Tactic.Ring

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

def BlockPartitionForm.codeA (E : BlockPartitionForm l A B) (a : Finset α) :
    Finset (Finset α) × Finset α :=
  (E.doubleBlocks.filter fun S=>blockHead S⊆a, a∩E.freeA)

def BlockPartitionForm.decodeA (E : BlockPartitionForm l A B)
    (q : Finset (Finset α) × Finset α) : Finset α :=
  E.stitch q.2 (fun S=>blockChoice S q.1)

theorem BlockPartitionForm.decode_codeA (E : BlockPartitionForm l A B)
    {a : Finset α} (ha:a∈A) : E.decodeA (E.codeA a)=a := by
  obtain ⟨hsub,hcard⟩ := (E.mem_A a).mp ha
  have hp : ∀ S∈E.blocks, a∩S=blockChoice S (E.codeA a).1 := by
    intro S hS
    apply blockChoice_of_inter_card _ (E.block_size S hS) (hcard S hS)
    intro hc
    simp [BlockPartitionForm.codeA,BlockPartitionForm.doubleBlocks,hS,hc]
  calc
    E.decodeA (E.codeA a) = E.stitch (a∩E.freeA) (fun S=>a∩S) := by
      unfold BlockPartitionForm.decodeA BlockPartitionForm.stitch
      congr 1
      ext t
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨S,hS,ht⟩
        exact ⟨S,hS,(hp S hS).symm ▸ ht⟩
      · rintro ⟨S,hS,ht⟩
        exact ⟨S,hS,(hp S hS) ▸ ht⟩
    _ = a := E.stitch_roundtrip hsub

theorem BlockPartitionForm.codeA_image (E : BlockPartitionForm l A B) :
    A.image E.codeA=(E.doubleBlocks.powerset).product E.freeA.powerset := by
  ext q
  constructor
  · intro hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro hq
    obtain ⟨hL,hZ⟩ := Finset.mem_product.mp hq
    have hLs := Finset.mem_powerset.mp hL
    have hZs := Finset.mem_powerset.mp hZ
    let a:=E.decodeA q
    have hp : ∀ S∈E.blocks,blockChoice S q.1⊆S := fun S _=>blockChoice_subset S q.1
    have hInter : ∀ S∈E.blocks,a∩S=blockChoice S q.1 :=
      fun S hS=>E.stitch_inter_block hZs E.core_freeA hp hS
    have hFree : a∩E.freeA=q.2 := E.stitch_inter_free hZs E.core_freeA hp
    have ha : a∈A := by
      apply (E.mem_A a).mpr
      refine ⟨E.stitch_subset hZs hp,?_⟩
      intro S hS
      rw [hInter S hS]
      exact blockChoice_card _ (E.block_size S hS)
    refine Finset.mem_image.mpr ⟨a,ha,Prod.ext ?_ hFree⟩
    change E.doubleBlocks.filter (fun S=>blockHead S⊆a)=q.1
    ext S
    constructor
    · intro hS
      obtain ⟨hm,hsub⟩ := Finset.mem_filter.mp hS
      obtain ⟨hK,hcard⟩ := Finset.mem_filter.mp hm
      apply (blockChoice_head_iff q.1 hcard).mp
      rw [←hInter S hK]
      intro t ht
      exact Finset.mem_inter.mpr ⟨hsub ht,blockHead_subset S ht⟩
    · intro hS
      have hm := hLs hS
      obtain ⟨hK,hcard⟩ := Finset.mem_filter.mp hm
      apply Finset.mem_filter.mpr
      refine ⟨hm,?_⟩
      have hh := (blockChoice_head_iff q.1 hcard).mpr hS
      rw [←hInter S hK] at hh
      exact hh.trans Finset.inter_subset_left

theorem BlockPartitionForm.card_A (E : BlockPartitionForm l A B) :
    A.card=2^E.doubleBlocks.card*2^E.freeA.card := by
  have hInj : Set.InjOn E.codeA (↑A : Set (Finset α)) := by
    intro a ha a' ha' h
    have hh := congrArg E.decodeA h
    rw [E.decode_codeA ha,E.decode_codeA ha'] at hh
    exact hh
  rw [←Finset.card_image_of_injOn hInj,E.codeA_image]
  change (E.doubleBlocks.powerset ×ˢ E.freeA.powerset).card = _
  rw [Finset.card_product,Finset.card_powerset,Finset.card_powerset]

def BlockPartitionForm.codeB (E : BlockPartitionForm l A B) (b : Finset α) :
    Finset (Finset α) × Finset α :=
  (E.blocks.filter fun S=>S⊆b,b∩E.freeB)

def BlockPartitionForm.decodeB (E : BlockPartitionForm l A B)
    (q : Finset (Finset α) × Finset α) : Finset α :=
  E.stitch q.2 (fun S=>if S∈q.1 then S else ∅)

theorem BlockPartitionForm.decode_codeB (E : BlockPartitionForm l A B)
    {b : Finset α} (hb:b∈B) : E.decodeB (E.codeB b)=b := by
  obtain ⟨hsub,hw,hcard⟩ := (E.mem_B b).mp hb
  have hp : ∀ S∈E.blocks, b∩S=if S∈(E.codeB b).1 then S else ∅ := by
    intro S hS
    by_cases h:S⊆b
    · have hm : S∈(E.codeB b).1 := Finset.mem_filter.mpr ⟨hS,h⟩
      rw [if_pos hm]
      ext t
      simp only [Finset.mem_inter]
      exact ⟨fun hh=>hh.2,fun ht=>⟨h ht,ht⟩⟩
    · have hm : S∉(E.codeB b).1 := fun ht=>h (Finset.mem_filter.mp ht).2
      rw [if_neg hm]
      exact Finset.disjoint_iff_inter_eq_empty.mp ((hw S hS).resolve_right h)
  calc
    E.decodeB (E.codeB b) = E.stitch (b∩E.freeB) (fun S=>b∩S) := by
      unfold BlockPartitionForm.decodeB BlockPartitionForm.stitch
      congr 1
      ext t
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨S,hS,ht⟩
        exact ⟨S,hS,(hp S hS).symm ▸ ht⟩
      · rintro ⟨S,hS,ht⟩
        exact ⟨S,hS,(hp S hS) ▸ ht⟩
    _ = b := E.stitch_roundtrip hsub

theorem BlockPartitionForm.codeB_image (E : BlockPartitionForm l A B) :
    B.image E.codeB=(E.blocks.powersetCard l).product E.freeB.powerset := by
  ext q
  constructor
  · intro hq
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.filter_subset _ _,((E.mem_B b).mp hb).2.2⟩,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro hq
    obtain ⟨hL,hZ⟩ := Finset.mem_product.mp hq
    obtain ⟨hLs,hLc⟩ := Finset.mem_powersetCard.mp hL
    have hZs := Finset.mem_powerset.mp hZ
    let b:=E.decodeB q
    have hp : ∀ S∈E.blocks,(if S∈q.1 then S else ∅)⊆S := by
      intro S hS
      split_ifs
      · exact fun _ h=>h
      · exact Finset.empty_subset _
    have hInter : ∀ S∈E.blocks,b∩S=if S∈q.1 then S else ∅ :=
      fun S hS=>E.stitch_inter_block hZs E.core_freeB hp hS
    have hFree : b∩E.freeB=q.2 := E.stitch_inter_free hZs E.core_freeB hp
    have hChosen : E.blocks.filter (fun S=>S⊆b)=q.1 := by
      ext S
      constructor
      · intro hS
        obtain ⟨hK,hs⟩ := Finset.mem_filter.mp hS
        by_contra hn
        have he := hInter S hK
        rw [if_neg hn] at he
        obtain ⟨t,ht⟩ := E.block_nonempty hK
        have hm := Finset.mem_inter.mpr ⟨hs ht,ht⟩
        rw [he] at hm
        exact Finset.notMem_empty _ hm
      · intro hS
        apply Finset.mem_filter.mpr
        refine ⟨hLs hS,?_⟩
        have he := hInter S (hLs hS)
        rw [if_pos hS] at he
        intro t ht
        rw [←he] at ht
        exact (Finset.mem_inter.mp ht).1
    have hb : b∈B := by
      apply (E.mem_B b).mpr
      refine ⟨E.stitch_subset hZs hp,?_,by rw [hChosen,hLc]⟩
      intro S hS
      have he := hInter S hS
      by_cases hmem:S∈q.1
      · right
        rw [if_pos hmem] at he
        intro t ht
        rw [←he] at ht
        exact (Finset.mem_inter.mp ht).1
      · left
        rw [if_neg hmem] at he
        exact Finset.disjoint_iff_inter_eq_empty.mpr he
    exact Finset.mem_image.mpr ⟨b,hb,Prod.ext hChosen hFree⟩

theorem BlockPartitionForm.card_B (E : BlockPartitionForm l A B) :
    B.card=E.blocks.card.choose l*2^E.freeB.card := by
  have hInj : Set.InjOn E.codeB (↑B : Set (Finset α)) := by
    intro b hb b' hb' h
    have hh := congrArg E.decodeB h
    rw [E.decode_codeB hb,E.decode_codeB hb'] at hh
    exact hh
  rw [←Finset.card_image_of_injOn hInj,E.codeB_image]
  change (E.blocks.powersetCard l ×ˢ E.freeB.powerset).card = _
  rw [Finset.card_product,Finset.card_powersetCard,Finset.card_powerset]

theorem BlockPartitionForm.product_eq (E : BlockPartitionForm l A B) (hl:0<l) :
    A.card*B.card*4^l = Nat.choose (2*l) l*2^Fintype.card α := by
  have hg := E.card_ground
  have hpow : (4:ℕ)^l=2^(2*l) := by rw [pow_mul]; norm_num
  rw [E.card_A,E.card_B,hpow]
  calc
    2^E.doubleBlocks.card*2^E.freeA.card*(E.blocks.card.choose l*2^E.freeB.card)*2^(2*l) =
      E.blocks.card.choose l*2^(E.doubleBlocks.card+E.freeA.card+E.freeB.card+2*l) := by
        rw [pow_add,pow_add,pow_add]
        ring
    _ = _ := by
      rcases E.block_count with hκ|hκ
      · rw [hκ,central_choose_double hl]
        rw [show E.doubleBlocks.card+E.freeA.card+E.freeB.card+2*l =
          Fintype.card α+1 by omega,pow_succ]
        ring
      · rw [hκ,show E.doubleBlocks.card+E.freeA.card+E.freeB.card+2*l =
          Fintype.card α by omega]

end
end ACZ

#print axioms ACZ.BlockPartitionForm.card_A
#print axioms ACZ.BlockPartitionForm.card_B
#print axioms ACZ.BlockPartitionForm.product_eq

