import ACZ.DenseEqualityBase

namespace ACZ

open scoped BigOperators

universe u

private theorem dense_card_delete {α : Type u} [Fintype α] [DecidableEq α]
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

private theorem eq_univ_of_delete_univ {α : Type u} [Fintype α] [DecidableEq α]
    {a : Finset α} {i : α} (hi : i ∈ a)
    (he : a.subtype (fun x => x ≠ i) = Finset.univ) :
    a = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  by_cases hx : x = i
  · subst x
    exact hi
  · have hm : (⟨x,hx⟩ : {x : α // x ≠ i}) ∈ a.subtype (fun x => x ≠ i) := by
      rw [he]
      exact Finset.mem_univ _
    exact Finset.mem_subtype.mp hm

private theorem univ_mem_of_delete_singleton {α : Type u} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} {i : α}
    (he : throughDelete A i = {Finset.univ}) :
    (Finset.univ : Finset α) ∈ A := by
  classical
  have hm : (Finset.univ : Finset {x : α // x ≠ i}) ∈ throughDelete A i := by
    rw [he]
    exact Finset.mem_singleton_self _
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
  obtain ⟨haA, hia⟩ := Finset.mem_filter.mp ha
  rwa [eq_univ_of_delete_univ hia hae] at haA

private theorem member_eq_univ_of_delete_singleton {α : Type u} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} {i : α} {a : Finset α}
    (he : throughDelete A i = {Finset.univ}) (ha : a ∈ A) (hi : i ∈ a) :
    a = Finset.univ := by
  classical
  have hm : a.subtype (fun x => x ≠ i) ∈ throughDelete A i :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha,hi⟩, rfl⟩
  rw [he] at hm
  exact eq_univ_of_delete_univ hi (Finset.mem_singleton.mp hm)

/-- Equality in the deletion average forces equality for every common-
coordinate slice; the smaller ground is the actual subtype. -/
theorem throughDelete_attains {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (h : ExactCross (l+1) A B)
    (hn : Fintype.card α < 2*(l+1))
    (he : A.card * B.card = Nat.choose (Fintype.card α) (l+1)) (i : α) :
    (throughDelete A i).card * (throughDelete B i).card =
      Nat.choose (Fintype.card {x : α // x ≠ i}) l := by
  classical
  let n := Fintype.card α
  have hpoint (j : α) :
      (throughDelete A j).card * (throughDelete B j).card ≤ Nat.choose (n-1) l := by
    have hc : Fintype.card {x : α // x ≠ j} = n-1 := dense_card_delete j
    have hsmall : Fintype.card {x : α // x ≠ j} ≤ 2*l := by
      rw [hc]
      dsimp [n]
      omega
    have hh := dense_product (throughDelete_cross h j) hsmall
    simpa only [hc] using hh
  have hbin : Nat.choose n (l+1) * (l+1) = n * Nat.choose (n-1) l := by
    simpa using (Nat.choose_mul (n:=n) (k:=l+1) (s:=1) (by omega))
  have hsum :
      (∑ j : α, (throughDelete A j).card * (throughDelete B j).card) =
      ∑ _j : α, Nat.choose (n-1) l := by
    calc
      _ = (l+1)*(A.card*B.card) := throughDelete_sum h
      _ = n * Nat.choose (n-1) l := by rw [he, Nat.mul_comm (l+1), hbin]
      _ = _ := by simp [n]
  have hEq := (Finset.sum_eq_sum_iff_of_le (fun j _ => hpoint j)).mp hsum i
    (Finset.mem_univ i)
  simpa only [dense_card_delete i] using hEq

private theorem families_nonempty_of_choose {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (hl : l ≤ Fintype.card α)
    (he : A.card * B.card = Nat.choose (Fintype.card α) l) :
    A.Nonempty ∧ B.Nonempty := by
  have hp : 0 < A.card * B.card := by
    rw [he]
    exact Nat.choose_pos hl
  have ha : 0 < A.card := by
    by_contra! hn
    have hz : A.card = 0 := by omega
    simp [hz] at hp
  have hb : 0 < B.card := by
    by_contra! hn
    have hz : B.card = 0 := by omega
    simp [hz] at hp
  exact ⟨Finset.card_pos.mp ha, Finset.card_pos.mp hb⟩

/-- If all slices are singleton-full/layer and the intersection is
smaller than the ground, the side containing the full set is the same
in every slice. This forces that entire family to be a singleton. -/
private theorem singleton_of_slice_forms {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (hl : 0 < l+1)
    (hn : l+1 < Fintype.card α) (h : ExactCross (l+1) A B)
    (he : A.card * B.card = Nat.choose (Fintype.card α) (l+1))
    (hA : (Finset.univ : Finset α) ∈ A)
    (hslice : ∀ i : α, DenseEqualityForm l (throughDelete A i) (throughDelete B i)) :
    A = {(Finset.univ : Finset α)} ∧
      B = (Finset.univ : Finset α).powersetCard (l+1) := by
  classical
  have hB : (Finset.univ : Finset α) ∉ B := by
    intro hb
    have hh := h _ hA _ hb
    rw [Finset.univ_inter, Finset.card_univ] at hh
    omega
  have hsingle (i : α) : throughDelete A i = {Finset.univ} := by
    rcases hslice i with ha|hb
    · exact ha.1
    · exact (hB (univ_mem_of_delete_singleton hb.1)).elim
  have hAn : A = {(Finset.univ : Finset α)} := by
    obtain ⟨_, hBn⟩ := families_nonempty_of_choose (le_of_lt hn) he
    obtain ⟨b, hb⟩ := hBn
    ext a
    constructor
    · intro ha
      have hab := h a ha b hb
      have hpos : 0 < (a ∩ b).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact Finset.mem_singleton.mpr
        (member_eq_univ_of_delete_singleton (hsingle i) ha (Finset.mem_inter.mp hi).1)
    · intro ha
      rwa [Finset.mem_singleton.mp ha]
  exact ⟨hAn, layer_of_singleton_full h he hAn⟩

/-- Dense-range equality by induction on intersection size. This includes
n=2*l−1, where the uniform equality theorem supplies the base. -/
theorem dense_equality_core (l : ℕ) :
    ∀ (α : Type u) [Fintype α] [DecidableEq α]
      (A B : Finset (Finset α)), 0 < l → l ≤ Fintype.card α →
      Fintype.card α ≤ 2*l-1 → ExactCross l A B →
      A.card * B.card = Nat.choose (Fintype.card α) l →
      DenseEqualityForm l A B := by
  induction l with
  | zero =>
    intro α _ _ A B hl
    omega
  | succ l ih =>
    intro α _ _ A B hl hln hn h he
    classical
    let n := Fintype.card α
    by_cases hbase : n = 2*(l+1)-1
    · exact dense_equality_boundary hl hbase h he
    obtain ⟨hAn,hBn⟩ := families_nonempty_of_choose hln he
    obtain ⟨a0,ha0⟩ := hAn
    obtain ⟨b0,hb0⟩ := hBn
    by_cases hfull : n = l+1
    · have hA : A = {(Finset.univ : Finset α)} := by
        have hwhole (a : Finset α) (ha : a∈A) : a = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hle := Finset.card_le_card (Finset.inter_subset_left (s₁:=a) (s₂:=b0))
          rw [h a ha b0 hb0] at hle
          have hle' := Finset.card_le_univ a
          dsimp [n] at hfull
          omega
        ext a
        constructor
        · exact fun ha => Finset.mem_singleton.mpr (hwhole a ha)
        · intro ha
          rw [Finset.mem_singleton.mp ha, ← hwhole a0 ha0]
          exact ha0
      exact Or.inl ⟨hA, layer_of_singleton_full h he hA⟩
    · have hnlt : Fintype.card α < 2*(l+1)-1 := by dsimp [n] at hbase; omega
      have hlarge : l+1 < Fintype.card α := by dsimp [n] at hfull; omega
      have hlpos : 0 < l := by omega
      have hslices (i : α) :
          DenseEqualityForm l (throughDelete A i) (throughDelete B i) := by
        have hc := dense_card_delete i
        have hsmall : Fintype.card {x : α // x ≠ i} ≤ 2*l-1 := by omega
        have hlin : l ≤ Fintype.card {x : α // x ≠ i} := by omega
        exact ih {x : α // x ≠ i} (throughDelete A i) (throughDelete B i)
          hlpos hlin hsmall (throughDelete_cross h i)
          (throughDelete_attains h (by omega) he i)
      have hpos : 0 < (a0 ∩ b0).card := by rw [h a0 ha0 b0 hb0]; omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
      rcases hslices i with hA | hB
      · exact Or.inl (singleton_of_slice_forms hl hlarge h he
          (univ_mem_of_delete_singleton hA.1) hslices)
      · apply Or.inr
        apply singleton_of_slice_forms hl hlarge h.symm
          (by simpa only [Nat.mul_comm B.card A.card] using he)
          (univ_mem_of_delete_singleton hB.1)
        intro j
        exact Or.symm (hslices j)

theorem dense_equality_iff {α : Type u} [Fintype α] [DecidableEq α]
    {l : ℕ} {A B : Finset (Finset α)} (hl : 0 < l)
    (hln : l ≤ Fintype.card α) (hn : Fintype.card α ≤ 2*l-1)
    (h : ExactCross l A B) :
    A.card * B.card = Nat.choose (Fintype.card α) l ↔ DenseEqualityForm l A B := by
  constructor
  · exact dense_equality_core l α A B hl hln hn h
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [Finset.card_powersetCard]

end ACZ

#print axioms ACZ.throughDelete_attains
#print axioms ACZ.dense_equality_core
#print axioms ACZ.dense_equality_iff

