import ACZ.ZeroEquality
import ACZ.DenseEquality

namespace ACZ

universe u

/-- For the sparse branch, exact maximum is precisely the uniform
bound after multiplication by 4^l. -/
theorem exactMaximum_scaled {n l : ℕ} (hn : 2*l ≤ n) :
    exactMaximum n l * 4^l = Nat.choose (2*l) l * 2^n := by
  have hp : (4:ℕ)^l = 2^(2*l) := by rw [pow_mul]; norm_num
  unfold exactMaximum
  split_ifs with hs
  · have he : n = 2*l := by omega
    rw [he, hp]
  · rw [hp, Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

theorem exactMaximum_zero (n : ℕ) : exactMaximum n 0 = 2^n := by
  by_cases h : n=0 <;> simp [exactMaximum,h]

theorem DenseEqualityForm.exactCross {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (h : DenseEqualityForm l A B) :
    ExactCross l A B := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.univ_inter]
    exact (Finset.mem_powersetCard.mp hb).2
  · intro a ha b hb
    rw [Finset.mem_singleton.mp hb, Finset.inter_univ]
    exact (Finset.mem_powersetCard.mp ha).2

/-- Exact characterization of all maximizers for feasible parameters.
The standard full-cube model retains its formally checked exceptional
l=1 descriptions, equivalent to standard blocks after interchanging
the families in ordinary mathematics. -/
theorem exactMaximum_equality_iff {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} (hln : l ≤ Fintype.card α) (A B : Finset (Finset α)) :
    (ExactCross l A B ∧ A.card * B.card = exactMaximum (Fintype.card α) l) ↔
    (l = 0 ∧ ∃ P Q : Finset α, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      A = P.powerset ∧ B = Q.powerset) ∨
    (0 < l ∧ Fintype.card α < 2*l ∧ DenseEqualityForm l A B) ∨
    (0 < l ∧ 2*l ≤ Fintype.card α ∧
      (Nonempty (EqualityForm l A B) ∨ Nonempty (EqualityForm l B A))) := by
  classical
  constructor
  · rintro ⟨h,he⟩
    by_cases h0 : l=0
    · subst l
      rw [exactMaximum_zero] at he
      exact Or.inl ⟨rfl,(zero_equality_iff h).mp he⟩
    · have hl : 0 < l := by omega
      by_cases hd : Fintype.card α < 2*l
      · have he' : A.card * B.card = Nat.choose (Fintype.card α) l := by
          simpa only [exactMaximum, if_pos (le_of_lt hd)] using he
        exact Or.inr (Or.inl ⟨hl,hd,
          (dense_equality_iff hl hln (by omega) h).mp he'⟩)
      · have hs : 2*l ≤ Fintype.card α := by omega
        have he' : A.card * B.card * 4^l = Nat.choose (2*l) l * 2^Fintype.card α := by
          rw [he, exactMaximum_scaled hs]
        exact Or.inr (Or.inr ⟨hl,hs,(acz_equality_iff hl A B).mp ⟨h,he'⟩⟩)
  · rintro (⟨h0,P,Q,hd,hU,rfl,rfl⟩ | ⟨hl,hd,hform⟩ | ⟨hl,hs,hform⟩)
    · subst l
      have h : ExactCross 0 P.powerset Q.powerset := by
        intro a ha b hb
        apply Finset.card_eq_zero.mpr
        ext i
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨hia,hib⟩
        exact (Finset.disjoint_left.mp hd) ((Finset.mem_powerset.mp ha) hia)
          ((Finset.mem_powerset.mp hb) hib)
      refine ⟨h,?_⟩
      rw [exactMaximum_zero]
      exact (zero_equality_iff h).mpr ⟨P,Q,hd,hU,rfl,rfl⟩
    · have h := hform.exactCross
      have he := (dense_equality_iff hl hln (by omega) h).mpr hform
      exact ⟨h, by simpa only [exactMaximum, if_pos (le_of_lt hd)] using he⟩
    · obtain ⟨h,he⟩ := (acz_equality_iff hl A B).mpr hform
      have hh : A.card * B.card * 4^l =
          exactMaximum (Fintype.card α) l * 4^l :=
        he.trans (exactMaximum_scaled hs).symm
      refine ⟨h, Nat.le_antisymm ?_ ?_⟩
      · exact Nat.le_of_mul_le_mul_right hh.le (by positivity)
      · exact Nat.le_of_mul_le_mul_right hh.ge (by positivity)

end ACZ

#print axioms ACZ.exactMaximum_scaled
#print axioms ACZ.exactMaximum_zero
#print axioms ACZ.DenseEqualityForm.exactCross
#print axioms ACZ.exactMaximum_equality_iff

