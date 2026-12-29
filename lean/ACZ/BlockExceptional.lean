import ACZ.BlockStandard

namespace ACZ

open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset (Finset α)}

theorem FullCubeModel.X_disjoint_Y (M : FullCubeModel A) (i j : Fin M.d) :
    Disjoint (M.X i) (M.Y j) := by
  apply Finset.disjoint_left.mpr
  intro t hx hy
  have h := (M.mem_X i t).mp hx
  rw [(M.mem_Y j t).mp hy] at h
  cases h

theorem FullCubeModel.exceptional_no_one (M : FullCubeModel A)
    {i : Fin M.d} (hY:M.Y i=M.selector) (t : α) :
    M.kind t≠.one := by
  intro h
  have ht : t∈M.selector := (M.mem_selector_iff t).mpr (Or.inl h)
  rw [←hY] at ht
  have hh := (M.mem_Y i t).mp ht
  rw [h] at hh
  cases hh

theorem FullCubeModel.exceptional_partition (M : FullCubeModel A)
    {i : Fin M.d} (hY:M.Y i=M.selector) (hYn:(M.Y i).Nonempty)
    (hother:∀j,j≠i→(M.X j).card=1 ∧ M.Y j=∅) :
    Disjoint M.zeroCoords M.freePos ∧
    Disjoint (M.X i∪M.Y i) M.zeroCoords ∧
    Disjoint (M.X i∪M.Y i) M.freePos ∧
    (M.X i∪M.Y i)∪M.zeroCoords∪M.freePos=Finset.univ := by
  refine ⟨?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro t h0 hf
    obtain ⟨j,hj,_⟩ := (M.mem_freePos t).mp hf
    rw [(M.mem_zeroCoords t).mp h0] at hj
    cases hj
  · apply Finset.disjoint_left.mpr
    intro t ht h0
    have hk := (M.mem_zeroCoords t).mp h0
    rcases Finset.mem_union.mp ht with hx|hy
    · have hh := (M.mem_X i t).mp hx
      rw [hk] at hh
      cases hh
    · have hh := (M.mem_Y i t).mp hy
      rw [hk] at hh
      cases hh
  · apply Finset.disjoint_left.mpr
    intro t ht hf
    obtain ⟨j,hj,hy⟩ := (M.mem_freePos t).mp hf
    rcases Finset.mem_union.mp ht with hx|hz
    · rw [(M.mem_X i t).mp hx] at hj
      have he := CoordKind.pos.inj hj
      subst j
      exact hYn.ne_empty hy
    · rw [(M.mem_Y i t).mp hz] at hj
      cases hj
  · ext t
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    cases hk:M.kind t with
    | zero => exact Or.inl (Or.inr ((M.mem_zeroCoords t).mpr hk))
    | one => exact (M.exceptional_no_one hY t hk).elim
    | pos j =>
      by_cases he:j=i
      · subst j
        exact Or.inl (Or.inl (Or.inl ((M.mem_X i t).mpr hk)))
      · exact Or.inr ((M.mem_freePos t).mpr ⟨j,hk,(hother j he).2⟩)
    | neg j =>
      have hs : t∈M.selector := M.Y_subset_selector j ((M.mem_Y j t).mpr hk)
      rw [←hY] at hs
      exact Or.inl (Or.inl (Or.inr hs))

theorem FullCubeModel.exceptional_match (M : FullCubeModel A)
    {i : Fin M.d} (hY:M.Y i=M.selector) (hYn:(M.Y i).Nonempty)
    (hother:∀j,j≠i→(M.X j).card=1 ∧ M.Y j=∅) (b : Finset α) :
    b∈M.matchingFamily 1 ↔
      b⊆(M.X i∪M.Y i)∪M.zeroCoords ∧
      (b∩M.X i).card=1 ∧ (b∩M.Y i).card=1 := by
  constructor
  · intro hb
    obtain ⟨hs,hm⟩ := (M.mem_matchingFamily 1 b).mp hb
    have hy : (b∩M.Y i).card=1 := by rwa [hY]
    refine ⟨?_,(hm i).trans hy,hy⟩
    intro t ht
    cases hk:M.kind t with
    | zero => exact Finset.mem_union_right _ ((M.mem_zeroCoords t).mpr hk)
    | one => exact (M.exceptional_no_one hY t hk).elim
    | pos j =>
      by_cases he:j=i
      · subst j
        exact Finset.mem_union_left _ (Finset.mem_union_left _ ((M.mem_X i t).mpr hk))
      · have hh := hm j
        rw [(hother j he).2,Finset.inter_empty,Finset.card_empty] at hh
        have hp := Finset.card_pos.mpr (⟨t,Finset.mem_inter.mpr
          ⟨ht,(M.mem_X j t).mpr hk⟩⟩ : (b∩M.X j).Nonempty)
        omega
    | neg j =>
      have hsel := M.Y_subset_selector j ((M.mem_Y j t).mpr hk)
      rw [←hY] at hsel
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hsel)
  · rintro ⟨hb,hx,hy⟩
    apply (M.mem_matchingFamily 1 b).mpr
    refine ⟨by rwa [←hY],?_⟩
    intro j
    by_cases he:j=i
    · subst j; rw [hx,hy]
    · rw [(hother j he).2,Finset.inter_empty,Finset.card_empty]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨htb,htX⟩ := Finset.mem_inter.mp ht
      have hf : t∈M.freePos := (M.mem_freePos t).mpr
        ⟨j,(M.mem_X j t).mp htX,(hother j he).2⟩
      obtain ⟨hd,hc0,hcf,_⟩ := M.exceptional_partition hY hYn hother
      rcases Finset.mem_union.mp (hb htb) with hc|hz
      · exact Finset.disjoint_left.mp hcf hc hf
      · exact Finset.disjoint_left.mp hd hz hf

theorem FullCubeModel.exceptional_mem_A (M : FullCubeModel A)
    {i : Fin M.d} (hY:M.Y i=M.selector) (hYn:(M.Y i).Nonempty)
    (hother:∀j,j≠i→(M.X j).card=1 ∧ M.Y j=∅) (a : Finset α) :
    a∈A ↔ a⊆(M.X i∪M.Y i)∪M.freePos ∧
      ((M.X i⊆a ∧ Disjoint a (M.Y i)) ∨ (M.Y i⊆a ∧ Disjoint a (M.X i))) := by
  constructor
  · intro ha
    rw [M.members] at ha
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    constructor
    · intro t ht
      cases hk:M.kind t with
      | zero => simp [M.modelMem_iff,kindVal,hk] at ht
      | one => exact (M.exceptional_no_one hY t hk).elim
      | pos j =>
        by_cases he:j=i
        · subst j
          exact Finset.mem_union_left _ (Finset.mem_union_left _ ((M.mem_X i t).mpr hk))
        · exact Finset.mem_union_right _ ((M.mem_freePos t).mpr ⟨j,hk,(hother j he).2⟩)
      | neg j =>
        have hs := M.Y_subset_selector j ((M.mem_Y j t).mpr hk)
        rw [←hY] at hs
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
    · by_cases hi:i∈s
      · left; constructor
        · intro t ht
          simp [M.modelMem_iff,kindVal,(M.mem_X i t).mp ht,hi]
        · apply Finset.disjoint_left.mpr
          intro t ht hy
          simp [M.modelMem_iff,kindVal,(M.mem_Y i t).mp hy,hi] at ht
      · right; constructor
        · intro t ht
          simp [M.modelMem_iff,kindVal,(M.mem_Y i t).mp ht,hi]
        · apply Finset.disjoint_left.mpr
          intro t ht hx
          simp [M.modelMem_iff,kindVal,(M.mem_X i t).mp hx,hi] at ht
  · rintro ⟨ha,hSide⟩
    let s : Finset (Fin M.d) := Finset.univ.filter fun j=>M.pivot j∈a
    have hs : ∀ j,j∈s↔M.pivot j∈a := by intro j; simp [s]
    have he : modeledSet M.kind s=a := by
      ext t
      cases hk:M.kind t with
      | zero =>
        have hz := (M.mem_zeroCoords t).mpr hk
        obtain ⟨hd,hcz,hcf,_⟩ := M.exceptional_partition hY hYn hother
        have hn:t∉a := by
          intro ht
          rcases Finset.mem_union.mp (ha ht) with hc|hf
          · exact Finset.disjoint_left.mp hcz hc hz
          · exact Finset.disjoint_left.mp hd hz hf
        simp [M.modelMem_iff,kindVal,hk,hn]
      | one => exact (M.exceptional_no_one hY t hk).elim
      | pos j =>
        by_cases hj:j=i
        · subst j
          rcases hSide with ⟨hx,hy⟩|⟨hy,hx⟩
          · have hp := hx (M.pivot_mem_X i)
            have ht := hx ((M.mem_X i t).mpr hk)
            simp [M.modelMem_iff,kindVal,hk,(hs i).mpr hp,ht]
          · have hp : M.pivot i∉a := fun h=>Finset.disjoint_left.mp hx h (M.pivot_mem_X i)
            have ht : t∉a := fun h=>Finset.disjoint_left.mp hx h ((M.mem_X i t).mpr hk)
            have hnot:i∉s := fun h=>hp ((hs i).mp h)
            simp [M.modelMem_iff,kindVal,hk,hnot,ht]
        · have hX := singleton_eq_of_card_one (hother j hj).1 (M.pivot_mem_X j)
          have ht := (M.mem_X j t).mpr hk
          rw [hX,Finset.mem_singleton] at ht
          by_cases hi:j∈s
          · have hh := (hs j).mp hi
            rw [←ht] at hh
            simp [M.modelMem_iff,kindVal,hk,hi,hh]
          · have hh : M.pivot j∉a := fun h=>hi ((hs j).mpr h)
            rw [←ht] at hh
            simp [M.modelMem_iff,kindVal,hk,hi,hh]
      | neg j =>
        have hyj := (M.mem_Y j t).mpr hk
        have hyi : t∈M.Y i := by rw [hY];exact M.Y_subset_selector j hyj
        have hh := (M.mem_Y i t).mp hyi
        rw [hk] at hh
        have hji := CoordKind.neg.inj hh
        subst j
        rcases hSide with ⟨hx,hy⟩|⟨hy,hx⟩
        · have hp := hx (M.pivot_mem_X i)
          have ht : t∉a := fun h=>Finset.disjoint_left.mp hy h hyi
          simp [M.modelMem_iff,kindVal,hk,(hs i).mpr hp,ht]
        · have hp : M.pivot i∉a := fun h=>Finset.disjoint_left.mp hx h (M.pivot_mem_X i)
          have hnot:i∉s := fun h=>hp ((hs i).mp h)
          have ht := hy hyi
          simp [M.modelMem_iff,kindVal,hk,hnot,ht]
    rw [←he]
    exact M.model_mem s

theorem two_blocks_whole_one {X Y a : Finset α} (hXY:X≠Y)
    (hX:X.Nonempty) (hY:Y.Nonempty) :
    ((∀ S∈({X,Y}:Finset (Finset α)),Disjoint a S∨S⊆a) ∧
      (({X,Y}:Finset (Finset α)).filter fun S=>S⊆a).card=1) ↔
      ((X⊆a ∧ Disjoint a Y)∨(Y⊆a ∧ Disjoint a X)) := by
  have hcount : (({X,Y}:Finset (Finset α)).filter fun S=>S⊆a).card=1 ↔
      (X⊆a ∧ ¬Y⊆a)∨(¬X⊆a ∧ Y⊆a) := by
    have he : (({X,Y}:Finset (Finset α)).filter fun S=>S⊆a) =
        (if X⊆a then {X} else ∅) ∪ (if Y⊆a then {Y} else ∅) := by
      ext S
      by_cases hx:X⊆a <;> by_cases hy:Y⊆a <;>
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,
          Finset.mem_union,hx,hy,if_true,if_false,Finset.notMem_empty] <;> aesop
    rw [he]
    by_cases hx:X⊆a <;> by_cases hy:Y⊆a <;> simp [hx,hy,hXY]
  constructor
  · rintro ⟨hw,hc⟩
    rcases hcount.mp hc with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact Or.inl ⟨hx,(hw Y (by simp)).resolve_right hy⟩
    · exact Or.inr ⟨hy,(hw X (by simp)).resolve_right hx⟩
  · intro hw
    refine ⟨?_,hcount.mpr ?_⟩
    · intro S hS
      simp only [Finset.mem_insert,Finset.mem_singleton] at hS
      rcases hS with rfl|rfl <;> rcases hw with ⟨hx,hy⟩|⟨hy,hx⟩ <;> tauto
    · rcases hw with ⟨hx,hy⟩|⟨hy,hx⟩
      · left; refine ⟨hx,?_⟩
        intro h
        obtain ⟨v,hv⟩ := hY
        exact Finset.disjoint_left.mp hy (h hv) hv
      · right; refine ⟨?_,hy⟩
        intro h
        obtain ⟨v,hv⟩ := hX
        exact Finset.disjoint_left.mp hx (h hv) hv

/-- All exceptional size combinations, including the unreversed (1,2)
    model, yield the same literal theorem by swapping the families. -/
theorem EqualityForm.blockPartition_exceptional (E : EqualityForm 1 A B)
    (hex:E.model.ExceptionalOneSizes) : Nonempty (BlockPartitionForm 1 B A) := by
  let M:=E.model
  obtain ⟨i,hlo,hhi,hY,_,hother⟩ := hex
  change 1≤(M.X i).card at hlo
  change (M.X i).card≤2 at hhi
  have hYc : (M.Y i).card=1∨(M.Y i).card=2 := by
    rw [hY]
    simpa using E.selector_size
  have hYn : (M.Y i).Nonempty := Finset.card_pos.mp (by rcases hYc with h|h <;> omega)
  have hXn : (M.X i).Nonempty := Finset.card_pos.mp (by omega)
  have hdis := M.X_disjoint_Y i i
  have hne : M.X i≠M.Y i := by
    intro h
    obtain ⟨v,hv⟩ := hXn
    exact Finset.disjoint_left.mp hdis hv (h ▸ hv)
  have hcore : ({M.X i,M.Y i}:Finset (Finset α)).biUnion id=M.X i∪M.Y i := by
    ext t; simp
  obtain ⟨hd,hc0,hcf,hG⟩ := M.exceptional_partition hY hYn hother
  refine ⟨⟨{M.X i,M.Y i},M.zeroCoords,M.freePos,?_,?_,?_,hd,?_,?_,?_,?_,?_⟩⟩
  · right; simp [hne]
  · intro S hS
    simp only [Finset.mem_insert,Finset.mem_singleton] at hS
    rcases hS with rfl|rfl
    · omega
    · exact hYc
  · intro S hS T hT hST
    simp only [Finset.mem_insert,Finset.mem_singleton] at hS hT
    rcases hS with rfl|rfl <;> rcases hT with rfl|rfl
    · exact (hST rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hST rfl).elim
  · rw [hcore]; exact hc0
  · rw [hcore]; exact hcf
  · rwa [hcore]
  · intro b
    rw [E.complete,hcore,M.exceptional_match hY hYn hother]
    constructor
    · rintro ⟨hb,hx,hy⟩
      refine ⟨hb,?_⟩
      intro S hS
      simp only [Finset.mem_insert,Finset.mem_singleton] at hS
      rcases hS with rfl|rfl <;> assumption
    · rintro ⟨hb,h⟩
      exact ⟨hb,h _ (by simp),h _ (by simp)⟩
  · intro a
    rw [hcore,M.exceptional_mem_A hY hYn hother,
      two_blocks_whole_one hne hXn hYn]

theorem EqualityForm.to_blockPartition {l : ℕ} (E : EqualityForm l A B) :
    Nonempty (BlockPartitionForm l A B) ∨ Nonempty (BlockPartitionForm l B A) := by
  rcases E.sizes with hs|⟨hl,hex⟩
  · exact Or.inl (E.blockPartition_standard hs)
  · subst l
    exact Or.inr (E.blockPartition_exceptional hex)

end
end ACZ

#print axioms ACZ.FullCubeModel.exceptional_match
#print axioms ACZ.FullCubeModel.exceptional_mem_A
#print axioms ACZ.EqualityForm.blockPartition_exceptional
#print axioms ACZ.EqualityForm.to_blockPartition

