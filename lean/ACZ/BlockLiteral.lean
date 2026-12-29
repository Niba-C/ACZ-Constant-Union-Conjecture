import ACZ.BlockExceptional
import ACZ.BlockCardinality
import ACZ.IndependentEqualityAll

namespace ACZ

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

/-- Exact equivalence of the old internal model and the paper's literal
    block-partition formulation, including all exceptional orientations. -/
theorem equalityForm_iff_blockPartition (hl:0<l) :
    (Nonempty (EqualityForm l A B) ∨ Nonempty (EqualityForm l B A)) ↔
      (Nonempty (BlockPartitionForm l A B) ∨ Nonempty (BlockPartitionForm l B A)) := by
  constructor
  · intro h
    rcases h with h|h
    · obtain ⟨E⟩ := h
      exact E.to_blockPartition
    · obtain ⟨E⟩ := h
      exact E.to_blockPartition.symm
  · intro h
    rcases h with h|h
    · obtain ⟨E⟩ := h
      exact (acz_equality_iff hl A B).mp ⟨E.exactCross,E.product_eq hl⟩
    · obtain ⟨E⟩ := h
      exact (acz_equality_iff hl A B).mp ⟨E.exactCross.symm,
        by simpa only [Nat.mul_comm B.card A.card] using E.product_eq hl⟩

theorem acz_block_equality_iff (hl:0<l) (A B : Finset (Finset α)) :
    (ExactCross l A B ∧ A.card*B.card*4^l=Nat.choose (2*l) l*2^Fintype.card α) ↔
      (Nonempty (BlockPartitionForm l A B) ∨ Nonempty (BlockPartitionForm l B A)) :=
  (acz_equality_iff hl A B).trans (equalityForm_iff_blockPartition hl)

/-- No truncated exponent is used in this conversion. In particular the
    boundary n=2l-1 belongs to the block classification. -/
theorem scaled_eq_iff_piecewise (hl:0<l) (hn:2*l-1≤Fintype.card α) :
    A.card*B.card*4^l=Nat.choose (2*l) l*2^Fintype.card α ↔
    A.card*B.card=(if Fintype.card α≤2*l then Nat.choose (Fintype.card α) l
      else Nat.choose (2*l) l*2^(Fintype.card α-2*l)) := by
  let n:=Fintype.card α
  change A.card*B.card*4^l=Nat.choose (2*l) l*2^n ↔
    A.card*B.card=(if n≤2*l then Nat.choose n l else Nat.choose (2*l) l*2^(n-2*l))
  have hn':2*l-1≤n:=hn
  have hpow : (4:ℕ)^l=2^(2*l) := by rw [pow_mul];norm_num
  have he : (if n≤2*l then Nat.choose n l else Nat.choose (2*l) l*2^(n-2*l))*4^l =
      Nat.choose (2*l) l*2^n := by
    by_cases hsmall:n≤2*l
    · rw [if_pos hsmall,hpow]
      by_cases heq:n=2*l
      · rw [heq]
      · have hboundary:n=2*l-1 := by omega
        rw [central_choose_double hl,←hboundary,
          show 2*l=n+1 by omega,pow_succ]
        ring
    · rw [if_neg hsmall,hpow,Nat.mul_assoc,←pow_add,
        show n-2*l+2*l=n by omega]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0<(4:ℕ)^l) (h.trans he.symm)
  · intro h
    rw [h]
    exact he

/-- Complete equality classification of the true finite-ground optimum,
    with the boundary assigned to the literal block theorem. -/
theorem acz_exactMaximum_block_equality_iff (hln:l≤Fintype.card α)
    (A B : Finset (Finset α)) :
    (ExactCross l A B ∧ A.card*B.card=
      (if Fintype.card α≤2*l then Nat.choose (Fintype.card α) l
       else Nat.choose (2*l) l*2^(Fintype.card α-2*l))) ↔
    (l=0 ∧ ∃ P Q : Finset α,Disjoint P Q ∧ P∪Q=Finset.univ ∧
      A=P.powerset ∧ B=Q.powerset) ∨
    (0<l ∧ Fintype.card α<2*l-1 ∧
      ((A={(Finset.univ:Finset α)} ∧ B=(Finset.univ:Finset α).powersetCard l) ∨
       (B={(Finset.univ:Finset α)} ∧ A=(Finset.univ:Finset α).powersetCard l))) ∨
    (0<l ∧ 2*l-1≤Fintype.card α ∧
      (Nonempty (BlockPartitionForm l A B) ∨ Nonempty (BlockPartitionForm l B A))) := by
  have hOld := IndependentACZEquality.literal_exact_maximum α l hln A B
  constructor
  · rintro ⟨hc,hp⟩
    by_cases hz:l=0
    · rcases hOld.mp ⟨hc,hp⟩ with h0|hd|hs
      · exact Or.inl h0
      · have hh:=hd.1;omega
      · have hh:=hs.1;omega
    · have hl:0<l:=by omega
      by_cases hd:Fintype.card α<2*l-1
      · rcases hOld.mp ⟨hc,hp⟩ with h0|hD|hS
        · exact (hz h0.1).elim
        · exact Or.inr (Or.inl ⟨hl,hd,hD.2.2⟩)
        · have hh:=hS.2.1;omega
      · have hn:2*l-1≤Fintype.card α:=by omega
        exact Or.inr (Or.inr ⟨hl,hn,(acz_block_equality_iff hl A B).mp
          ⟨hc,(scaled_eq_iff_piecewise hl hn).mpr hp⟩⟩)
  · rintro (h0|hD|hS)
    · exact hOld.mpr (Or.inl h0)
    · exact hOld.mpr (Or.inr (Or.inl ⟨hD.1,by have hh:=hD.2.1;omega,hD.2.2⟩))
    · obtain ⟨hl,hn,hform⟩:=hS
      obtain ⟨hc,hp⟩:=(acz_block_equality_iff hl A B).mpr hform
      exact ⟨hc,(scaled_eq_iff_piecewise hl hn).mp hp⟩

/-- The exact block predicate, written only using standard finite sets.
    The two membership rules may be exchanged, and no model appears. -/
theorem blockPartition_iff_literal :
    (Nonempty (BlockPartitionForm l A B) ∨ Nonempty (BlockPartitionForm l B A)) ↔
    ∃ K : Finset (Finset α), ∃ X Y : Finset α,
      (K.card=2*l-1∨K.card=2*l) ∧
      (∀ S∈K,S.card=1∨S.card=2) ∧
      (∀ S∈K,∀ T∈K,S≠T→Disjoint S T) ∧
      Disjoint X Y ∧ Disjoint (K.biUnion id) X ∧ Disjoint (K.biUnion id) Y ∧
      K.biUnion id∪X∪Y=Finset.univ ∧
      (((∀ a : Finset α,a∈A↔a⊆K.biUnion id∪X ∧ ∀ S∈K,(a∩S).card=1) ∧
        (∀ b : Finset α,b∈B↔b⊆K.biUnion id∪Y ∧
          (∀ S∈K,Disjoint b S∨S⊆b) ∧ (K.filter fun S=>S⊆b).card=l)) ∨
       ((∀ a : Finset α,a∈B↔a⊆K.biUnion id∪X ∧ ∀ S∈K,(a∩S).card=1) ∧
        (∀ b : Finset α,b∈A↔b⊆K.biUnion id∪Y ∧
          (∀ S∈K,Disjoint b S∨S⊆b) ∧ (K.filter fun S=>S⊆b).card=l))) := by
  constructor
  · intro h
    rcases h with h|h
    · obtain ⟨E⟩ := h
      exact ⟨E.blocks,E.freeA,E.freeB,E.block_count,E.block_size,E.block_disjoint,
        E.free_disjoint,E.core_freeA,E.core_freeB,E.ground,Or.inl ⟨E.mem_A,E.mem_B⟩⟩
    · obtain ⟨E⟩ := h
      exact ⟨E.blocks,E.freeA,E.freeB,E.block_count,E.block_size,E.block_disjoint,
        E.free_disjoint,E.core_freeA,E.core_freeB,E.ground,Or.inr ⟨E.mem_A,E.mem_B⟩⟩
  · rintro ⟨K,X,Y,hK,hS,hD,hXY,hCX,hCY,hG,hM⟩
    rcases hM with ⟨hA,hB⟩|⟨hA,hB⟩
    · exact Or.inl ⟨⟨K,X,Y,hK,hS,hD,hXY,hCX,hCY,hG,hA,hB⟩⟩
    · exact Or.inr ⟨⟨K,X,Y,hK,hS,hD,hXY,hCX,hCY,hG,hA,hB⟩⟩

end
end ACZ

namespace IndependentACZBlockEquality

universe u

/-- Literal statement of the paper's Theorem 3. Every condition on
    the right is expressed by Finset membership, disjointness, and card. -/
theorem literal_theorem3 (α : Type u) [Fintype α] [DecidableEq α]
    (l : ℕ) (hl:0<l) (A B : Finset (Finset α)) :
    ((∀ a∈A,∀ b∈B,(a∩b).card=l) ∧
      A.card*B.card*4^l=Nat.choose (2*l) l*2^Fintype.card α) ↔
    ∃ K : Finset (Finset α), ∃ X Y : Finset α,
      (K.card=2*l-1∨K.card=2*l) ∧
      (∀ S∈K,S.card=1∨S.card=2) ∧
      (∀ S∈K,∀ T∈K,S≠T→Disjoint S T) ∧
      Disjoint X Y ∧ Disjoint (K.biUnion id) X ∧ Disjoint (K.biUnion id) Y ∧
      K.biUnion id∪X∪Y=Finset.univ ∧
      (((∀ a : Finset α,a∈A↔a⊆K.biUnion id∪X ∧ ∀ S∈K,(a∩S).card=1) ∧
        (∀ b : Finset α,b∈B↔b⊆K.biUnion id∪Y ∧
          (∀ S∈K,Disjoint b S∨S⊆b) ∧ (K.filter fun S=>S⊆b).card=l)) ∨
       ((∀ a : Finset α,a∈B↔a⊆K.biUnion id∪X ∧ ∀ S∈K,(a∩S).card=1) ∧
        (∀ b : Finset α,b∈A↔b⊆K.biUnion id∪Y ∧
          (∀ S∈K,Disjoint b S∨S⊆b) ∧ (K.filter fun S=>S⊆b).card=l))) :=
  (ACZ.acz_block_equality_iff hl A B).trans ACZ.blockPartition_iff_literal

/-- Literal statement of Corollary 4, for every feasible intersection
    size. The sparse branch includes n=2l-1 exactly as in the paper. -/
theorem literal_exact_maximum (α : Type u) [Fintype α] [DecidableEq α]
    (l : ℕ) (hln:l≤Fintype.card α) (A B : Finset (Finset α)) :
    ((∀ a∈A,∀ b∈B,(a∩b).card=l) ∧
      A.card*B.card=(if Fintype.card α≤2*l then Nat.choose (Fintype.card α) l
        else Nat.choose (2*l) l*2^(Fintype.card α-2*l))) ↔
    (l=0 ∧ ∃ P Q : Finset α,Disjoint P Q ∧ P∪Q=Finset.univ ∧
      A=P.powerset ∧ B=Q.powerset) ∨
    (0<l ∧ Fintype.card α<2*l-1 ∧
      ((A={(Finset.univ:Finset α)} ∧ B=(Finset.univ:Finset α).powersetCard l) ∨
       (B={(Finset.univ:Finset α)} ∧ A=(Finset.univ:Finset α).powersetCard l))) ∨
    (0<l ∧ 2*l-1≤Fintype.card α ∧
      ∃ K : Finset (Finset α),∃ X Y : Finset α,
        (K.card=2*l-1∨K.card=2*l) ∧
        (∀ S∈K,S.card=1∨S.card=2) ∧
        (∀ S∈K,∀ T∈K,S≠T→Disjoint S T) ∧
        Disjoint X Y ∧ Disjoint (K.biUnion id) X ∧ Disjoint (K.biUnion id) Y ∧
        K.biUnion id∪X∪Y=Finset.univ ∧
        (((∀ a : Finset α,a∈A↔a⊆K.biUnion id∪X ∧ ∀ S∈K,(a∩S).card=1) ∧
          (∀ b : Finset α,b∈B↔b⊆K.biUnion id∪Y ∧
            (∀ S∈K,Disjoint b S∨S⊆b) ∧ (K.filter fun S=>S⊆b).card=l)) ∨
         ((∀ a : Finset α,a∈B↔a⊆K.biUnion id∪X ∧ ∀ S∈K,(a∩S).card=1) ∧
          (∀ b : Finset α,b∈A↔b⊆K.biUnion id∪Y ∧
            (∀ S∈K,Disjoint b S∨S⊆b) ∧ (K.filter fun S=>S⊆b).card=l)))) := by
  rw [←ACZ.blockPartition_iff_literal]
  exact ACZ.acz_exactMaximum_block_equality_iff hln A B

end IndependentACZBlockEquality

#print axioms ACZ.equalityForm_iff_blockPartition
#print axioms ACZ.acz_block_equality_iff
#print axioms ACZ.scaled_eq_iff_piecewise
#print axioms ACZ.acz_exactMaximum_block_equality_iff
#print axioms ACZ.blockPartition_iff_literal
#print axioms IndependentACZBlockEquality.literal_theorem3
#print axioms IndependentACZBlockEquality.literal_exact_maximum

