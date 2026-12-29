import ACZ.Upper
import ACZ.Sharpness

namespace ACZ

open scoped BigOperators

universe u

/-- Delete i from the family of all sets that contain i, using the
actual smaller ground type rather than retaining an unused coordinate. -/
def throughDelete {α : Type u} [DecidableEq α]
    (A : Finset (Finset α)) (i : α) : Finset (Finset {x : α // x ≠ i}) :=
  (A.filter (fun a => i ∈ a)).image (Finset.subtype (fun x => x ≠ i))

theorem throughDelete_card {α : Type u} [DecidableEq α]
    (A : Finset (Finset α)) (i : α) :
    (throughDelete A i).card = (A.filter (fun a => i ∈ a)).card := by
  classical
  unfold throughDelete
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  have hia : i ∈ a := (Finset.mem_filter.mp ha).2
  have hib : i ∈ b := (Finset.mem_filter.mp hb).2
  ext x
  by_cases hx : x = i
  · subst x
    exact ⟨fun _ => hib, fun _ => hia⟩
  · have hm := congrArg (fun s : Finset {x : α // x ≠ i} =>
      (⟨x,hx⟩ : {x : α // x ≠ i}) ∈ s) he
    simpa only [Finset.mem_subtype] using Iff.of_eq hm

theorem throughDelete_cross {α : Type u} [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)}
    (h : ExactCross (l+1) A B) (i : α) :
    ExactCross l (throughDelete A i) (throughDelete B i) := by
  classical
  intro a ha b hb
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨haA, hia⟩ := Finset.mem_filter.mp ha0
  obtain ⟨hbB, hib⟩ := Finset.mem_filter.mp hb0
  have hinter :
      a0.subtype (fun x => x ≠ i) ∩ b0.subtype (fun x => x ≠ i) =
        (a0 ∩ b0).subtype (fun x => x ≠ i) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_subtype]
  have hfilter : (a0 ∩ b0).filter (fun x => x ≠ i) = (a0 ∩ b0).erase i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hinter, Finset.card_subtype, hfilter, Finset.card_erase_of_mem
      (Finset.mem_inter.mpr ⟨hia, hib⟩), h a0 haA b0 hbB]
  omega

private theorem card_ground_delete {α : Type u} [Fintype α] [DecidableEq α]
    (i : α) : Fintype.card {x : α // x ≠ i} = Fintype.card α - 1 := by
  classical
  let e : {x : α // x = i} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨i,rfl⟩
      left_inv := fun x => Subtype.ext x.property.symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  have hc : Fintype.card {x : α // x = i} = 1 := by
    simpa using Fintype.card_congr e
  rw [Fintype.card_subtype_compl (fun x : α => x = i), hc]

/-- Count each (a,b) once for each of its exactly l common elements. -/
theorem throughDelete_sum {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (h : ExactCross l A B) :
    (∑ i : α, (throughDelete A i).card * (throughDelete B i).card) =
      l * (A.card * B.card) := by
  classical
  calc
    _ = ∑ i : α, ∑ a ∈ A, ∑ b ∈ B, (if i ∈ a ∩ b then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [throughDelete_card, Finset.card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hia : i ∈ a <;> by_cases hib : i ∈ b <;>
        simp [hia, hib, Finset.mem_inter]
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ i : α, (if i ∈ a ∩ b then 1 else 0 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a ∈ A, ∑ b ∈ B, l := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_boole]
      have hf : (Finset.univ : Finset α).filter (fun i => i ∈ a ∩ b) = a ∩ b := by
        ext i
        simp
      simpa only [Nat.cast_id, hf] using h a ha b hb
    _ = _ := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The sharp dense bound, including all impossible and zero cases.
The only non-elementary input is the already proved universal result
at n = 2l. For n < 2l we delete each common coordinate and average. -/
theorem dense_product_core (l : ℕ) :
    ∀ (α : Type u) [Fintype α] [DecidableEq α]
      (A B : Finset (Finset α)), ExactCross l A B →
      Fintype.card α ≤ 2*l → A.card * B.card ≤ Nat.choose (Fintype.card α) l := by
  induction l with
  | zero =>
    intro α _ _ A B h hn
    have hz : Fintype.card α = 0 := by omega
    have hempty (a : Finset α) : a = ∅ := by
      apply Finset.card_eq_zero.mp
      have hc := Finset.card_le_card (Finset.subset_univ a)
      rw [Finset.card_univ, hz] at hc
      omega
    have ha : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [hempty a, hempty b]
    have hb : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [hempty a, hempty b]
    simpa using Nat.mul_le_mul ha hb
  | succ l ih =>
    intro α _ _ A B h hn
    classical
    let n := Fintype.card α
    change n ≤ 2*(l+1) at hn
    change A.card * B.card ≤ Nat.choose n (l+1)
    by_cases hn0 : n = 2*(l+1)
    · have hu := acz_product (show 0 < l+1 by omega) A B h
      change A.card * B.card * 4^(l+1) ≤
        Nat.choose (2*(l+1)) (l+1) * 2^n at hu
      have hp : (2:ℕ)^n = 4^(l+1) := by
        rw [hn0, pow_mul]
        norm_num
      rw [hp, ← hn0] at hu
      exact Nat.le_of_mul_le_mul_right hu (by positivity)
    · have hnlt : n < 2*(l+1) := by omega
      have hpoint (i : α) :
          (throughDelete A i).card * (throughDelete B i).card ≤ Nat.choose (n-1) l := by
        have hc : Fintype.card {x : α // x ≠ i} = n-1 := card_ground_delete i
        have hsmall : Fintype.card {x : α // x ≠ i} ≤ 2*l := by omega
        have hh := ih {x : α // x ≠ i} (throughDelete A i) (throughDelete B i)
          (throughDelete_cross h i) hsmall
        simpa only [hc] using hh
      have hbin : Nat.choose n (l+1) * (l+1) = n * Nat.choose (n-1) l := by
        simpa using (Nat.choose_mul (n:=n) (k:=l+1) (s:=1) (by omega))
      have hmul : (l+1)*(A.card*B.card) ≤ (l+1)*Nat.choose n (l+1) := by
        calc
          _ = ∑ i : α, (throughDelete A i).card * (throughDelete B i).card :=
            (throughDelete_sum h).symm
          _ ≤ ∑ _i : α, Nat.choose (n-1) l :=
            Finset.sum_le_sum (fun i _ => hpoint i)
          _ = n * Nat.choose (n-1) l := by simp [n]
          _ = _ := by rw [← hbin, Nat.mul_comm]
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

theorem dense_product {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (h : ExactCross l A B)
    (hn : Fintype.card α ≤ 2*l) :
    A.card * B.card ≤ Nat.choose (Fintype.card α) l :=
  dense_product_core l α A B h hn

/-- Disjoint cross-pairs have an injective union map, including when
some of the ground coordinates are used by neither family. -/
theorem zero_product {α : Type u} [Fintype α] [DecidableEq α]
    {A B : Finset (Finset α)} (h : ExactCross 0 A B) :
    A.card * B.card ≤ 2^Fintype.card α := by
  classical
  let f : Finset α × Finset α → Finset α := fun q => q.1 ∪ q.2
  have hi : Set.InjOn f ↑(A.product B) := by
    intro q hq q' hq' he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hq
    obtain ⟨ha',hb'⟩ := Finset.mem_product.mp hq'
    have hn (a b : Finset α) (ha : a∈A) (hb : b∈B) (i : α) :
        i∈a → i∈b → False := by
      intro hia hib
      have hc := Finset.card_eq_zero.mp (h a ha b hb)
      have hm : i ∈ a ∩ b := Finset.mem_inter.mpr ⟨hia,hib⟩
      rw [hc] at hm
      simp at hm
    apply Prod.ext
    · ext i
      constructor
      · intro hm
        have hu : i∈q.1 ∪ q.2 := Finset.mem_union_left _ hm
        change q.1 ∪ q.2 = q'.1 ∪ q'.2 at he
        rw [he] at hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact h1
        · exact (hn _ _ ha hb' i hm h2).elim
      · intro hm
        have hu : i∈q'.1 ∪ q'.2 := Finset.mem_union_left _ hm
        change q.1 ∪ q.2 = q'.1 ∪ q'.2 at he
        rw [← he] at hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact h1
        · exact (hn _ _ ha' hb i hm h2).elim
    · ext i
      constructor
      · intro hm
        have hu : i∈q.1 ∪ q.2 := Finset.mem_union_right _ hm
        change q.1 ∪ q.2 = q'.1 ∪ q'.2 at he
        rw [he] at hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact (hn _ _ ha' hb i h1 hm).elim
        · exact h2
      · intro hm
        have hu : i∈q'.1 ∪ q'.2 := Finset.mem_union_right _ hm
        change q.1 ∪ q.2 = q'.1 ∪ q'.2 at he
        rw [←he] at hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact (hn _ _ ha hb' i h1 hm).elim
        · exact h2
  have hc : ((A.product B).image f).card = A.card * B.card := by
    rw [Finset.card_image_of_injOn hi]
    exact Finset.card_product _ _
  have hs : (A.product B).image f ⊆ (Finset.univ : Finset α).powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.subset_univ s)
  have hh := Finset.card_le_card hs
  rw [hc, Finset.card_powerset, Finset.card_univ] at hh
  exact hh

/-- Exact maximum for every n and l. The first branch also covers l>n
(and hence the value zero), and both branches agree at n=2l. -/
def exactMaximum (n l : ℕ) : ℕ :=
  if n ≤ 2*l then Nat.choose n l
  else Nat.choose (2*l) l * 2^(n-2*l)

theorem exactMaximum_upper {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (h : ExactCross l A B) :
    A.card * B.card ≤ exactMaximum (Fintype.card α) l := by
  classical
  unfold exactMaximum
  split_ifs with hn
  · exact dense_product h hn
  · by_cases hz : l=0
    · subst l
      simpa using zero_product h
    · have hl : 0<l := by omega
      have hu := acz_product hl A B h
      have hp : (4:ℕ)^l = 2^(2*l) := by rw [pow_mul]; norm_num
      have hp2 : (2:ℕ)^Fintype.card α =
          2^(Fintype.card α-2*l)*2^(2*l) := by
        rw [←pow_add]
        congr 1
        omega
      rw [hp,hp2,←mul_assoc] at hu
      exact Nat.le_of_mul_le_mul_right hu (by positivity)

/-- A singleton fixed block and the actual sharp family attain the
piecewise exact maximum. When l>n this family is empty as required. -/
theorem exactMaximum_attained (α : Type u) [Fintype α] [DecidableEq α] (l : ℕ) :
    ∃ A B : Finset (Finset α), ExactCross l A B ∧
      A.card * B.card = exactMaximum (Fintype.card α) l := by
  classical
  let n := Fintype.card α
  let m := min n (2*l)
  obtain ⟨H, _, hH⟩ := Finset.exists_subset_card_eq
    (n:=m) (s:=(Finset.univ : Finset α)) (by simpa [m,n] using Nat.min_le_left n (2*l))
  refine ⟨{H}, sharpFamily l H, sharpFamily_cross l H, ?_⟩
  rw [Finset.card_singleton, one_mul, sharpFamily_card, hH,
      Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, hH]
  change Nat.choose m l * 2^(n-m) = exactMaximum n l
  unfold exactMaximum
  split_ifs with hn
  · simp [m, Nat.min_eq_left hn]
  · simp [m, Nat.min_eq_right (le_of_not_ge hn)]

end ACZ

#print axioms ACZ.throughDelete_card
#print axioms ACZ.throughDelete_cross
#print axioms ACZ.throughDelete_sum
#print axioms ACZ.dense_product
#print axioms ACZ.zero_product
#print axioms ACZ.exactMaximum_upper
#print axioms ACZ.exactMaximum_attained
