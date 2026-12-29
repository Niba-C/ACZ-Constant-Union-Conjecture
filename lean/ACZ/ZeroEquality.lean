import ACZ.Dense

namespace ACZ

universe u

/-- All equality cases for zero exact cross-intersection. -/
theorem zero_equality_iff {α : Type u} [Fintype α] [DecidableEq α]
    {A B : Finset (Finset α)} (h : ExactCross 0 A B) :
    A.card * B.card = 2 ^ Fintype.card α ↔
      ∃ P Q : Finset α, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
        A = P.powerset ∧ B = Q.powerset := by
  classical
  constructor
  · intro he
    let P : Finset α := A.biUnion id
    let Q : Finset α := B.biUnion id
    have hd : Disjoint P Q := by
      apply Finset.disjoint_left.mpr
      intro i hiP hiQ
      obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hiP
      obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hiQ
      have hm : i ∈ a ∩ b := Finset.mem_inter.mpr ⟨hia, hib⟩
      rw [Finset.card_eq_zero.mp (h a ha b hb)] at hm
      simpa using hm
    have hA : A ⊆ P.powerset := by
      intro a ha
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨a, ha, hi⟩
    have hB : B ⊆ Q.powerset := by
      intro b hb
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨b, hb, hi⟩
    have hAc := Finset.card_le_card hA
    have hBc := Finset.card_le_card hB
    have hp : A.card * B.card ≤ (P ∪ Q).powerset.card := by
      rw [Finset.card_powerset, Finset.card_union_of_disjoint hd, pow_add]
      simpa only [Finset.card_powerset] using Nat.mul_le_mul hAc hBc
    have hpsub : (P ∪ Q).powerset ⊆ (Finset.univ : Finset α).powerset := by
      intro s hs
      exact Finset.mem_powerset.mpr (Finset.subset_univ s)
    have hpcard : (Finset.univ : Finset α).powerset.card ≤ (P ∪ Q).powerset.card := by
      rw [Finset.card_powerset, Finset.card_univ, ← he]
      exact hp
    have hpe := Finset.eq_of_subset_of_card_le hpsub hpcard
    have hU : P ∪ Q = Finset.univ := by
      have hm : (Finset.univ : Finset α) ∈ (P ∪ Q).powerset := by
        rw [hpe]
        exact Finset.mem_powerset.mpr (Finset.subset_univ _)
      exact Finset.Subset.antisymm (Finset.subset_univ _) (Finset.mem_powerset.mp hm)
    have hprod : P.powerset.card * Q.powerset.card = A.card * B.card := by
      rw [Finset.card_powerset, Finset.card_powerset, ← pow_add,
        ← Finset.card_union_of_disjoint hd, hU, Finset.card_univ, he]
    have hPpos : 0 < P.powerset.card := by
      rw [Finset.card_powerset]
      positivity
    have hQpos : 0 < Q.powerset.card := by
      rw [Finset.card_powerset]
      positivity
    have hA' : P.powerset.card ≤ A.card := by
      apply Nat.le_of_mul_le_mul_right _ hQpos
      calc
        P.powerset.card * Q.powerset.card = A.card * B.card := hprod
        _ ≤ A.card * Q.powerset.card := Nat.mul_le_mul_left _ hBc
    have hB' : Q.powerset.card ≤ B.card := by
      apply Nat.le_of_mul_le_mul_left _ hPpos
      calc
        P.powerset.card * Q.powerset.card = A.card * B.card := hprod
        _ ≤ P.powerset.card * B.card := Nat.mul_le_mul_right _ hAc
    exact ⟨P, Q, hd, hU, Finset.eq_of_subset_of_card_le hA hA',
      Finset.eq_of_subset_of_card_le hB hB'⟩
  · rintro ⟨P, Q, hd, hU, rfl, rfl⟩
    rw [Finset.card_powerset, Finset.card_powerset, ← pow_add,
      ← Finset.card_union_of_disjoint hd, hU, Finset.card_univ]

end ACZ

#print axioms ACZ.zero_equality_iff

