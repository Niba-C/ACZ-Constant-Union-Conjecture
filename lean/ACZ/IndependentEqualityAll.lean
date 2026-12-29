import ACZ.ExactMaximumEquality

namespace IndependentACZEquality

universe u

theorem literal_zero (α : Type u) [Fintype α] [DecidableEq α]
    (A B : Finset (Finset α)) :
    ((∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = 0) ∧
      A.card * B.card = 2^Fintype.card α) ↔
    ∃ P Q : Finset α, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      A = P.powerset ∧ B = Q.powerset := by
  constructor
  · rintro ⟨h,he⟩
    exact (ACZ.zero_equality_iff h).mp he
  · intro hf
    have hh := (ACZ.exactMaximum_equality_iff
      (show 0 ≤ Fintype.card α by omega) A B).mpr (Or.inl ⟨rfl,hf⟩)
    exact ⟨hh.1, by simpa only [ACZ.exactMaximum_zero] using hh.2⟩

theorem literal_dense (α : Type u) [Fintype α] [DecidableEq α]
    (l : ℕ) (hl : 0 < l) (hln : l ≤ Fintype.card α)
    (hn : Fintype.card α < 2*l) (A B : Finset (Finset α)) :
    ((∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = l) ∧
      A.card * B.card = Nat.choose (Fintype.card α) l) ↔
    (A = {(Finset.univ : Finset α)} ∧
       B = (Finset.univ : Finset α).powersetCard l) ∨
    (B = {(Finset.univ : Finset α)} ∧
       A = (Finset.univ : Finset α).powersetCard l) := by
  constructor
  · rintro ⟨h,he⟩
    exact (ACZ.dense_equality_iff hl hln (by omega) h).mp he
  · intro hf
    have h := ACZ.DenseEqualityForm.exactCross hf
    exact ⟨h,(ACZ.dense_equality_iff hl hln (by omega) h).mpr hf⟩

theorem literal_exact_maximum (α : Type u) [Fintype α] [DecidableEq α]
    (l : ℕ) (hln : l ≤ Fintype.card α) (A B : Finset (Finset α)) :
    ((∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = l) ∧
      A.card * B.card =
        (if Fintype.card α ≤ 2*l then Nat.choose (Fintype.card α) l
         else Nat.choose (2*l) l * 2^(Fintype.card α-2*l))) ↔
    (l = 0 ∧ ∃ P Q : Finset α, Disjoint P Q ∧
      P ∪ Q = Finset.univ ∧ A = P.powerset ∧ B = Q.powerset) ∨
    (0 < l ∧ Fintype.card α < 2*l ∧
      ((A = {(Finset.univ : Finset α)} ∧ B = (Finset.univ : Finset α).powersetCard l) ∨
       (B = {(Finset.univ : Finset α)} ∧ A = (Finset.univ : Finset α).powersetCard l))) ∨
    (0 < l ∧ 2*l ≤ Fintype.card α ∧
      (Nonempty (ACZ.EqualityForm l A B) ∨ Nonempty (ACZ.EqualityForm l B A))) := by
  simpa only [ACZ.ExactCross, ACZ.exactMaximum, ACZ.DenseEqualityForm] using
    (ACZ.exactMaximum_equality_iff hln A B)

end IndependentACZEquality

#print axioms IndependentACZEquality.literal_zero
#print axioms IndependentACZEquality.literal_dense
#print axioms IndependentACZEquality.literal_exact_maximum

