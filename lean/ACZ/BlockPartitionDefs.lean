import ACZ.EqualityConverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)} {l : ℕ}

/-- The literal block partition in the equality theorem. No affine model
    or coordinate-rigidity predicate occurs in these fields. -/
structure BlockPartitionForm (l : ℕ) (A B : Finset (Finset α)) where
  blocks : Finset (Finset α)
  freeA : Finset α
  freeB : Finset α
  block_count : blocks.card = 2*l-1 ∨ blocks.card = 2*l
  block_size : ∀ S ∈ blocks, S.card=1 ∨ S.card=2
  block_disjoint : ∀ S ∈ blocks, ∀ T ∈ blocks, S≠T → Disjoint S T
  free_disjoint : Disjoint freeA freeB
  core_freeA : Disjoint (blocks.biUnion id) freeA
  core_freeB : Disjoint (blocks.biUnion id) freeB
  ground : blocks.biUnion id ∪ freeA ∪ freeB = Finset.univ
  mem_A : ∀ a : Finset α, a∈A ↔
    a⊆blocks.biUnion id ∪ freeA ∧ ∀ S∈blocks,(a∩S).card=1
  mem_B : ∀ b : Finset α, b∈B ↔
    b⊆blocks.biUnion id ∪ freeB ∧
      (∀ S∈blocks, Disjoint b S ∨ S⊆b) ∧
      (blocks.filter fun S=>S⊆b).card=l

theorem singleton_eq_of_card_one {S : Finset α} {t : α}
    (hS : S.card=1) (ht : t∈S) : S={t} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rw [Finset.mem_singleton] at hz
    rwa [hz]
  · rw [Finset.card_singleton,hS]

theorem eq_pair_of_card_two {S : Finset α} {t u : α}
    (hS:S.card=2) (ht:t∈S) (hu:u∈S) (hne:t≠u) : S={t,u} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  · simp [hne,hS]

theorem mem_inter_singleton_iff_card {b : Finset α} {t : α} :
    (b∩{t}).card=1 ↔ t∈b := by
  by_cases ht:t∈b
  · have he : b∩{t}={t} := by ext z; simp [Finset.mem_inter]; aesop
    simp [he,ht]
  · have he : b∩{t}=∅ := by ext z; simp [Finset.mem_inter]; aesop
    simp [he,ht]

theorem inter_pair_card_one {b : Finset α} {t u : α} (hne:t≠u) :
    (b∩{t,u}).card=1 ↔ (t∈b ∧ u∉b) ∨ (t∉b ∧ u∈b) := by
  by_cases ht:t∈b <;> by_cases hu:u∈b
  · have he : b∩{t,u}={t,u} := by ext z; simp [Finset.mem_inter]; aesop
    simp [he,ht,hu,hne]
  · have he : b∩{t,u}={t} := by ext z; simp [Finset.mem_inter]; aesop
    simp [he,ht,hu]
  · have he : b∩{t,u}={u} := by ext z; simp [Finset.mem_inter]; aesop
    simp [he,ht,hu]
  · have he : b∩{t,u}=∅ := by ext z; simp [Finset.mem_inter]; aesop
    simp [he,ht,hu]

theorem whole_pair_iff {b : Finset α} {t u : α} :
    (Disjoint b {t,u} ∨ ({t,u}:Finset α)⊆b) ↔ (t∈b ↔ u∈b) := by
  constructor
  · rintro (h|h)
    · have h1 : t∉b := fun ht => Finset.disjoint_left.mp h ht (by simp)
      have h2 : u∉b := fun hu => Finset.disjoint_left.mp h hu (by simp)
      simp [h1,h2]
    · have h1 : t∈b := h (by simp)
      have h2 : u∈b := h (by simp)
      simp [h1,h2]
  · intro h
    by_cases ht:t∈b
    · right
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ht
      · exact h.mp ht
    · left
      apply Finset.disjoint_left.mpr
      intro z hz hb
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl|rfl
      · exact ht hz
      · exact ht (h.mpr hz)

theorem whole_singleton (b : Finset α) (t : α) :
    Disjoint b {t} ∨ ({t}:Finset α)⊆b := by
  by_cases h:t∈b
  · right; simpa using h
  · left
    apply Finset.disjoint_left.mpr
    intro z hz hs
    rw [Finset.mem_singleton] at hs
    subst z
    exact h hz

theorem BlockPartitionForm.mem_core (E : BlockPartitionForm l A B) (t : α) :
    t∈E.blocks.biUnion id ↔ ∃ S∈E.blocks,t∈S := by
  simp

theorem BlockPartitionForm.block_nonempty (E : BlockPartitionForm l A B)
    {S : Finset α} (hS:S∈E.blocks) : S.Nonempty := by
  apply Finset.card_pos.mp
  rcases E.block_size S hS with h|h <;> omega

theorem BlockPartitionForm.mem_block_unique (E : BlockPartitionForm l A B)
    {S T : Finset α} {t : α} (hS:S∈E.blocks) (hT:T∈E.blocks)
    (ht:t∈S) (hu:t∈T) : S=T := by
  by_contra hne
  exact Finset.disjoint_left.mp (E.block_disjoint S hS T hT hne) ht hu

theorem BlockPartitionForm.block_subset_core (E : BlockPartitionForm l A B)
    {S : Finset α} (hS:S∈E.blocks) : S⊆E.blocks.biUnion id := by
  intro t ht
  exact (E.mem_core t).mpr ⟨S,hS,ht⟩

theorem BlockPartitionForm.exactCross (E : BlockPartitionForm l A B) :
    ExactCross l A B := by
  intro a ha b hb
  obtain ⟨haSub,haCard⟩ := (E.mem_A a).mp ha
  obtain ⟨hbSub,hbWhole,hbCard⟩ := (E.mem_B b).mp hb
  let L := E.blocks.filter fun S=>S⊆b
  have he : a∩b = L.biUnion (fun S=>a∩S) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hta,htb⟩ := Finset.mem_inter.mp ht
      have htCore : t∈E.blocks.biUnion id := by
        rcases Finset.mem_union.mp (haSub hta) with hc|hf
        · exact hc
        · rcases Finset.mem_union.mp (hbSub htb) with hc|hf'
          · exact hc
          · exact (Finset.disjoint_left.mp E.free_disjoint hf hf').elim
      obtain ⟨S,hS,htS⟩ := (E.mem_core t).mp htCore
      have hSb : S⊆b := by
        rcases hbWhole S hS with hd|hs
        · exact (Finset.disjoint_left.mp hd htb htS).elim
        · exact hs
      exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,hSb⟩,
        Finset.mem_inter.mpr ⟨hta,htS⟩⟩
    · intro ht
      obtain ⟨S,hS,htS⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp htS).1,
        (Finset.mem_filter.mp hS).2 (Finset.mem_inter.mp htS).2⟩
  have hdis : (↑L : Set (Finset α)).PairwiseDisjoint (fun S=>a∩S) := by
    intro S hS T hT hne
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact Finset.disjoint_left.mp
      (E.block_disjoint S (Finset.mem_filter.mp hS).1 T (Finset.mem_filter.mp hT).1 hne)
      (Finset.mem_inter.mp ht).2 (Finset.mem_inter.mp hu).2
  rw [he,Finset.card_biUnion hdis]
  calc
    ∑ S∈L,(a∩S).card = ∑ _S∈L,1 := Finset.sum_congr rfl (fun S hS=>
      haCard S (Finset.mem_filter.mp hS).1)
    _ = L.card := by simp
    _ = l := hbCard

end
end ACZ

#print axioms ACZ.BlockPartitionForm.exactCross

