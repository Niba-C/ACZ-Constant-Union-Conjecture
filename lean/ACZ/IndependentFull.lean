import ACZ.Dense
import Mathlib.Data.Fintype.Fin

namespace ACZ

universe u

/-- Literal upper bound on actual finite set families, with no custom
cross-intersection or extremal-value predicate in its statement. -/
theorem acz_full_exact_upper (α : Type u) [Fintype α] [DecidableEq α]
    (l : ℕ) (A B : Finset (Finset α))
    (h : ∀ a ∈ A, ∀ b ∈ B, (a∩b).card=l) :
    A.card*B.card ≤
      if Fintype.card α ≤ 2*l then Nat.choose (Fintype.card α) l
      else Nat.choose (2*l) l * 2^(Fintype.card α-2*l) := by
  exact exactMaximum_upper (l:=l) h

/-- Literal attainment for every l, allowing the empty family when
the specified intersection is impossible. -/
theorem acz_full_exact_attained (α : Type u) [Fintype α] [DecidableEq α]
    (l : ℕ) :
    ∃ A B : Finset (Finset α),
      (∀ a∈A, ∀ b∈B, (a∩b).card=l) ∧
      A.card*B.card =
        if Fintype.card α ≤ 2*l then Nat.choose (Fintype.card α) l
        else Nat.choose (2*l) l * 2^(Fintype.card α-2*l) := by
  exact exactMaximum_attained α l

private def complFamily {α : Type u} [Fintype α] [DecidableEq α]
    (A : Finset (Finset α)) : Finset (Finset α) :=
  A.image (fun a => Finset.univ \ a)

private theorem compl_involutive {α : Type u} [Fintype α] [DecidableEq α]
    (a : Finset α) : Finset.univ \ (Finset.univ \ a) = a := by
  ext x
  simp

private theorem complFamily_card {α : Type u} [Fintype α] [DecidableEq α]
    (A : Finset (Finset α)) : (complFamily A).card = A.card := by
  unfold complFamily
  apply Finset.card_image_of_injOn
  intro a _ b _ he
  have hh := congrArg (fun s : Finset α => Finset.univ \ s) he
  simpa only [compl_involutive] using hh

private theorem compl_inter (α : Type u) [Fintype α] [DecidableEq α]
    (a b : Finset α) :
    (Finset.univ \ a) ∩ (Finset.univ \ b) = Finset.univ \ (a∪b) := by
  ext x
  simp

private theorem compl_union (α : Type u) [Fintype α] [DecidableEq α]
    (a b : Finset α) :
    (Finset.univ \ a) ∪ (Finset.univ \ b) = Finset.univ \ (a∩b) := by
  classical
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_inter]
  tauto

/-- Complementing an actual constant-union pair gives actual constant
intersection, preserving the cardinalities of both families. -/
private theorem compl_exactCross {α : Type u} [Fintype α] [DecidableEq α]
    {δ : ℕ} {A B : Finset (Finset α)}
    (h : ∀ a∈A, ∀ b∈B, (a∪b).card=δ) :
    ExactCross (Fintype.card α-δ) (complFamily A) (complFamily B) := by
  intro a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b0,hb0,rfl⟩ := Finset.mem_image.mp hb
  rw [compl_inter α, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, h a0 ha0 b0 hb0]

private theorem compl_exactUnion {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (h : ExactCross l A B) :
    ∀ a∈complFamily A, ∀ b∈complFamily B, (a∪b).card=Fintype.card α-l := by
  intro a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b0,hb0,rfl⟩ := Finset.mem_image.mp hb
  rw [compl_union α, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, h a0 ha0 b0 hb0]

private theorem exactMaximum_union_expression {n δ : ℕ} (hδ : δ≤n) :
    exactMaximum n (n-δ) =
      if 2*δ≤n then Nat.choose n δ
      else Nat.choose (2*(n-δ)) (n-δ) * 2^(2*δ-n) := by
  unfold exactMaximum
  by_cases hd : 2*δ≤n
  · have hd' : n≤2*(n-δ) := by omega
    rw [if_pos hd, if_pos hd']
    exact Nat.choose_symm hδ
  · have hd' : ¬ n≤2*(n-δ) := by omega
    rw [if_neg hd, if_neg hd']
    rw [show n-2*(n-δ)=2*δ-n by omega]

/-- Literal, complete constant-union upper bound in the original
union-size parameter δ. -/
theorem acz_full_union_upper (α : Type u) [Fintype α] [DecidableEq α]
    (δ : ℕ) (A B : Finset (Finset α))
    (hδ : δ≤Fintype.card α)
    (h : ∀ a∈A, ∀ b∈B, (a∪b).card=δ) :
    A.card*B.card ≤
      if 2*δ≤Fintype.card α then Nat.choose (Fintype.card α) δ
      else Nat.choose (2*(Fintype.card α-δ)) (Fintype.card α-δ) *
          2^(2*δ-Fintype.card α) := by
  have hu := exactMaximum_upper (compl_exactCross h)
  rw [complFamily_card, complFamily_card, exactMaximum_union_expression hδ] at hu
  exact hu

/-- Literal constant-union attainment for every possible δ. -/
theorem acz_full_union_attained (α : Type u) [Fintype α] [DecidableEq α]
    (δ : ℕ) (hδ : δ≤Fintype.card α) :
    ∃ A B : Finset (Finset α),
      (∀ a∈A, ∀ b∈B, (a∪b).card=δ) ∧
      A.card*B.card =
        if 2*δ≤Fintype.card α then Nat.choose (Fintype.card α) δ
        else Nat.choose (2*(Fintype.card α-δ)) (Fintype.card α-δ) *
            2^(2*δ-Fintype.card α) := by
  obtain ⟨A,B,h,hc⟩ := exactMaximum_attained α (Fintype.card α-δ)
  refine ⟨complFamily A, complFamily B, ?_, ?_⟩
  · intro a ha b hb
    have hh := compl_exactUnion h a ha b hb
    rw [show Fintype.card α-(Fintype.card α-δ)=δ by omega] at hh
    exact hh
  · rw [complFamily_card,complFamily_card,hc,exactMaximum_union_expression hδ]

/-- When a prescribed union size exceeds the ground size, the product
is zero (one of the families must be empty). -/
theorem acz_union_impossible (α : Type u) [Fintype α] [DecidableEq α]
    (δ : ℕ) (A B : Finset (Finset α))
    (hδ : Fintype.card α < δ)
    (h : ∀ a∈A, ∀ b∈B, (a∪b).card=δ) :
    A.card*B.card=0 := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      have hh := Finset.card_le_card (Finset.subset_univ (a∪b))
      rw [h a ha b hb,Finset.card_univ] at hh
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

/-- Each fixed-block construction contributes at most the exact
maximum. This establishes one direction of the original maximum over
possible block sizes without an additional binomial estimate. -/
theorem exactMaximum_block_upper {n l m : ℕ} (hm : m≤n) :
    Nat.choose m l * 2^(n-m) ≤ exactMaximum n l := by
  classical
  obtain ⟨H,_,hH⟩ := Finset.exists_subset_card_eq
    (n:=m) (s:=(Finset.univ : Finset (Fin n))) (by simpa using hm)
  have hh := exactMaximum_upper (sharpFamily_cross l H)
  rw [Finset.card_singleton,one_mul,sharpFamily_card,hH,
    Finset.card_sdiff_of_subset (Finset.subset_univ H),
    Finset.card_univ,hH,Fintype.card_fin] at hh
  exact hh

/-- The exact maximum is attained at a block size min(n,2l). Together
with exactMaximum_block_upper this is an actual maximum over the
integer block parameter. -/
theorem exactMaximum_block_attained (n l : ℕ) :
    ∃ m≤n, Nat.choose m l * 2^(n-m)=exactMaximum n l := by
  refine ⟨min n (2*l),Nat.min_le_left _ _,?_⟩
  unfold exactMaximum
  split_ifs with h
  · simp [Nat.min_eq_left h]
  · simp [Nat.min_eq_right (le_of_not_ge h)]

/-- The original constant-union construction's multiplier 2^m and
binomial choice are an equivalent maximum over m in [0,δ]. -/
theorem exactMaximum_union_block_upper {n δ m : ℕ} (hδ : δ≤n) (hm : m≤δ) :
    2^m * Nat.choose (n-m) (δ-m) ≤
      if 2*δ≤n then Nat.choose n δ
      else Nat.choose (2*(n-δ)) (n-δ) * 2^(2*δ-n) := by
  have hh := exactMaximum_block_upper (n:=n) (l:=n-δ) (m:=n-m) (by omega)
  have hs : δ-m≤n-m := by omega
  have hc := Nat.choose_symm hs
  rw [show n-m-(δ-m)=n-δ by omega] at hc
  rw [hc,show n-(n-m)=m by omega, mul_comm,
    exactMaximum_union_expression hδ] at hh
  exact hh

theorem exactMaximum_union_block_attained {n δ : ℕ} (hδ : δ≤n) :
    ∃ m≤δ, 2^m * Nat.choose (n-m) (δ-m) =
      if 2*δ≤n then Nat.choose n δ
      else Nat.choose (2*(n-δ)) (n-δ) * 2^(2*δ-n) := by
  by_cases h : 2*δ≤n
  · exact ⟨0, Nat.zero_le _, by simp [h]⟩
  · refine ⟨2*δ-n, by omega, ?_⟩
    have hh : n-(2*δ-n)=2*(n-δ) := by omega
    have hh' : δ-(2*δ-n)=n-δ := by omega
    rw [hh,hh',if_neg h,mul_comm]

end ACZ

#print axioms ACZ.acz_full_exact_upper
#print axioms ACZ.acz_full_exact_attained
#print axioms ACZ.acz_full_union_upper
#print axioms ACZ.acz_full_union_attained
#print axioms ACZ.acz_union_impossible
#print axioms ACZ.exactMaximum_block_upper
#print axioms ACZ.exactMaximum_block_attained
#print axioms ACZ.exactMaximum_union_block_upper
#print axioms ACZ.exactMaximum_union_block_attained
