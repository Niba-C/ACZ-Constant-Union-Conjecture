import ACZ.WeightedLevel
import ACZ.RigidityFiber

open scoped BigOperators

namespace ACZ
namespace WeightFibers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Trace as a subset of the new finite ground type. -/
def traceOn (S U : Finset α) : Finset U := S.subtype (fun i => i∈U)

@[simp] theorem mem_traceOn {S U : Finset α} {i : U} :
    i∈traceOn S U ↔ i.val∈S := by
  simp [traceOn]

theorem traceOn_eq_iff {S T U : Finset α} :
    traceOn S U=traceOn T U ↔ S∩U=T∩U := by
  constructor
  · intro h
    ext i
    by_cases hi : i∈U
    · have H := congrArg (fun q : Finset U => (⟨i,hi⟩:U)∈q) h
      simpa [hi] using iff_of_eq H
    · simp [hi]
  · intro h
    ext i
    have H := congrArg (fun q : Finset α => i.val∈q) h
    simpa [i.property] using iff_of_eq H

theorem weightSum_traceOn (w : α→ℚ) (S U : Finset α) :
    weightSum (fun i:U=>w i.val) (traceOn S U) = weightSum w (S∩U) := by
  unfold weightSum traceOn
  rw [Finset.sum_subtype_eq_sum_filter]
  congr 1

theorem weightSum_split (w : α→ℚ) (S T : Finset α) :
    weightSum w S = weightSum w (S∩T)+weightSum w (S \ T) := by
  rw [weightSum_sdiff (s:=S∩T) (t:=S) Finset.inter_subset_left]
  rw [show S \ (S∩T)=S \ T by ext i; simp]

theorem traceOn_compl_eq {S T U : Finset α} (hU : U=Finset.univ \ T) :
    S∩U=S \ T := by
  rw [hU]
  ext i
  simp

theorem weightSum_compl_trace (w : α→ℚ) (S T U : Finset α)
    (hU : U=Finset.univ \ T) :
    weightSum w S=weightSum w (S∩T)+weightSum (fun i:U=>w i.val) (traceOn S U) := by
  rw [weightSum_traceOn, traceOn_compl_eq hU]
  exact weightSum_split w S T

open RigidityFiber

private theorem fiber_trace_weight {w : α→ℚ} {H : ℚ} {T U u s : Finset α}
    (hU : U=Finset.univ \ T) (hs : s∈fiber (weightedLevel w H) T u) :
    weightSum (fun i:U=>w i.val) (traceOn s U)=H-weightSum w u := by
  have h := mem_fiber.mp hs
  have hsW := mem_weightedLevel.mp h.1
  have hg := weightSum_compl_trace w s T U hU
  rw [h.2,hsW] at hg
  linarith

private theorem fiber_trace_inj (F : Finset (Finset α)) (T U u : Finset α)
    (hU : U=Finset.univ \ T) :
    Set.InjOn (fun s : Finset α=>traceOn s U) (↑(fiber F T u) : Set (Finset α)) := by
  intro s hs t ht heq
  apply fiber_sdiff_inj F T u hs ht
  have hh := traceOn_eq_iff.mp heq
  rwa [traceOn_compl_eq hU,traceOn_compl_eq hU] at hh

theorem fiber_card_le_rank {w : α→ℚ} {H : ℚ} {T U u : Finset α} {R : ℕ}
    (hU : U=Finset.univ \ T) (hwpos : ∀ i:U,0<w i.val)
    (hwle : ∀ i:U,w i.val≤1) (hr : (R:ℚ)-1<H-weightSum w u) :
    ((fiber (weightedLevel w H) T u).card:ℚ) ≤ (2:ℚ)^U.card*p R := by
  let G := (fiber (weightedLevel w H) T u).image (fun s=>traceOn s U)
  have hGc : G.card=(fiber (weightedLevel w H) T u).card :=
    Finset.card_image_of_injOn (fiber_trace_inj _ T U u hU)
  have hsub : G⊆weightedLevel (fun i:U=>w i.val) (H-weightSum w u) := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    exact mem_weightedLevel.mpr (fiber_trace_weight hU ha)
  have hD := (density_mono hsub).trans (weighted_level_density_le_of_lt hwpos hwle hr)
  unfold density at hD
  rw [hGc,Fintype.card_coe] at hD
  have hh := (div_le_iff₀ (by positivity)).mp hD
  simpa only [mul_comm] using hh

/-- Conditioning on two possible traces with distinct trace weights; the remaining
    projections form one genuine short-interval family. -/
private theorem two_fibers_family {w : α→ℚ} {H : ℚ} {T U u v : Finset α}
    (hU : U=Finset.univ \ T) (huv : weightSum w u<weightSum w v)
    (hgap : ∀ i:U,weightSum w v-weightSum w u<w i.val) :
    ∃ G : Finset (Finset U),
      G.card=(fiber (weightedLevel w H) T u).card+(fiber (weightedLevel w H) T v).card ∧
      IsAntichain (fun s t : Finset U=>s⊆t) (↑G : Set (Finset U)) ∧
      ∀ s∈G, H-weightSum w v≤weightSum (fun i:U=>w i.val) s ∧
        weightSum (fun i:U=>w i.val) s≤H-weightSum w u := by
  let F := weightedLevel w H
  let C := fiber F T u ∪ fiber F T v
  let G := C.image (fun s=>traceOn s U)
  have hne : u≠v := by intro h; subst v; exact lt_irrefl _ huv
  have hdisj : Disjoint (fiber F T u) (fiber F T v) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact hne ((mem_fiber.mp hs).2.symm.trans (mem_fiber.mp ht).2)
  have hinj : Set.InjOn (fun s=>traceOn s U) (↑C : Set (Finset α)) := by
    intro a ha b hb he
    have ha' : a∈fiber F T u ∨ a∈fiber F T v := Finset.mem_union.mp ha
    have hb' : b∈fiber F T u ∨ b∈fiber F T v := Finset.mem_union.mp hb
    rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb'
    · exact fiber_trace_inj F T U u hU ha' hb' he
    · have h1 := fiber_trace_weight hU ha'
      have h2 := fiber_trace_weight hU hb'
      change traceOn a U=traceOn b U at he
      rw [he] at h1
      exfalso
      linarith
    · have h1 := fiber_trace_weight hU ha'
      have h2 := fiber_trace_weight hU hb'
      change traceOn a U=traceOn b U at he
      rw [he] at h1
      exfalso
      linarith
    · exact fiber_trace_inj F T U v hU ha' hb' he
  have hcard : G.card=(fiber F T u).card+(fiber F T v).card := by
    change (C.image _).card=_
    rw [Finset.card_image_of_injOn hinj]
    exact Finset.card_union_of_disjoint hdisj
  have hwin : ∀ s∈G, H-weightSum w v≤weightSum (fun i:U=>w i.val) s ∧
      weightSum (fun i:U=>w i.val) s≤H-weightSum w u := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_union.mp ha with ha|ha
    · have h := fiber_trace_weight hU ha
      rw [h]
      constructor <;> linarith
    · have h := fiber_trace_weight hU ha
      rw [h]
      constructor <;> linarith
  refine ⟨G,hcard,antichain_of_weight_window G (w:=fun i:U=>w i.val)
    (lo:=H-weightSum w v) (hi:=H-weightSum w u) (by linarith) ?_ hwin,hwin⟩
  intro i
  linarith [hgap i]

private theorem two_fibers_card_le_sperner {w : α→ℚ} {H : ℚ} {T U u v : Finset α}
    (hU : U=Finset.univ \ T) (huv : weightSum w u<weightSum w v)
    (hgap : ∀ i:U,weightSum w v-weightSum w u<w i.val) :
    ((fiber (weightedLevel w H) T u).card+(fiber (weightedLevel w H) T v).card)
      ≤ U.card.choose (U.card/2) := by
  obtain ⟨G,hcard,hanti,_⟩ := two_fibers_family hU huv hgap
  rw [← hcard]
  simpa using hanti.sperner

theorem two_fibers_card_le_rank {w : α→ℚ} {H : ℚ} {T U u v : Finset α}
    {R : ℕ} (hU : U=Finset.univ \ T) (huv : weightSum w u<weightSum w v)
    (hgap : ∀ i:U,weightSum w v-weightSum w u<w i.val)
    (hwle : ∀ i:U,w i.val≤1) (hr : (R:ℚ)-1<H-weightSum w v) :
    ((fiber (weightedLevel w H) T u).card:ℚ)+((fiber (weightedLevel w H) T v).card:ℚ)
      ≤ (2:ℚ)^U.card*p R := by
  obtain ⟨G,hcard,hanti,hwin⟩ := two_fibers_family hU huv hgap
  have hD := antichain_density_le_p G hanti
    (fun s hs=>weight_window_rank hwle hr (hwin s hs).1)
  unfold density at hD
  rw [hcard,Fintype.card_coe,Nat.cast_add] at hD
  have hh := (div_le_iff₀ (by positivity)).mp hD
  simpa only [mul_comm] using hh

/-- Partition the fiber for a fixed trace when an extra bit is inspected. -/
private theorem fiber_insert_split (F : Finset (Finset α)) (T u : Finset α)
    (x : α) (hx : x∉T) (hu : u⊆T) :
    fiber F T u = fiber F (insert x T) u ∪ fiber F (insert x T) (insert x u) := by
  have hxu : x∉u := fun h=>hx (hu h)
  have htrace : ∀ s : Finset α, s∩insert x T =
      if x∈s then insert x (s∩T) else s∩T := by
    intro s
    ext i
    by_cases hi : i=x
    · subst i
      by_cases h : x∈s <;> simp [h,hx]
    · by_cases h : x∈s <;> simp [h,hi]
  ext s
  simp only [mem_fiber,Finset.mem_union]
  rw [htrace s]
  by_cases hxs : x∈s
  · simp only [hxs,ite_true]
    have hnot : insert x (s∩T) ≠ u := by
      intro h
      exact hxu (h ▸ Finset.mem_insert_self x (s∩T))
    have hh : insert x (s∩T)=insert x u ↔ s∩T=u := by
      constructor
      · intro h
        have H := congrArg (fun v : Finset α=>v.erase x) h
        simpa [hx,hxu] using H
      · intro h; rw [h]
    simp [hnot,hh]
  · simp only [hxs,ite_false]
    have hnot : s∩T≠insert x u := by
      intro h
      exact hx ((Finset.mem_inter.mp (h.symm ▸ Finset.mem_insert_self x u)).2)
    simp [hnot]

/-- Main heavy/light bound: condition on other light bits, then use a true
    union of two short-interval heavy families. -/
theorem weightedHeavyLight_density_le {w : α→ℚ} {H : ℚ}
    (hwpos : ∀ i,0<w i) (x : α) (hx : w x≤1/2) :
    density (weightedLevel w H) ≤
      p (((Finset.univ.filter (fun i:α=>1/2<w i)).card+1)/2)/2 := by
  let U : Finset α := Finset.univ.filter (fun i=>1/2<w i)
  let T : Finset α := Finset.univ \ U
  let V : Finset α := T.erase x
  let F := weightedLevel w H
  have hUx : x∉U := by
    simp [U]
    simpa [div_eq_mul_inv] using hx
  have hTx : x∈T := by simp [T,hUx]
  have hVx : x∉V := by simp [V]
  have hTV : T=insert x V := (Finset.insert_erase hTx).symm
  have hU : U=Finset.univ \ T := by ext i; simp [T]
  have hbound : ∀ u∈V.powerset, ((fiber F V u).card:ℚ)≤(U.card.choose (U.card/2):ℚ) := by
    intro u hu
    have huV := Finset.mem_powerset.mp hu
    have hxu : x∉u := fun h=>hVx (huV h)
    have hsum : weightSum w (insert x u)=w x+weightSum w u := by
      unfold weightSum
      rw [Finset.sum_insert hxu]
    have huv : weightSum w u<weightSum w (insert x u) := by
      rw [hsum]; linarith [hwpos x]
    have hgap : ∀ i:U,weightSum w (insert x u)-weightSum w u<w i.val := by
      intro i
      have hi : 1/2<w i.val := by simpa [U] using i.property
      rw [hsum]
      linarith
    have hsplit := fiber_insert_split F V u x hVx huV
    rw [← hTV] at hsplit
    have hdisj : Disjoint (fiber F T u) (fiber F T (insert x u)) := by
      apply Finset.disjoint_left.mpr
      intro s ha hb
      have he := (mem_fiber.mp ha).2.symm.trans (mem_fiber.mp hb).2
      exact hxu (he.symm ▸ Finset.mem_insert_self x u)
    rw [hsplit,Finset.card_union_of_disjoint hdisj]
    exact_mod_cast (two_fibers_card_le_sperner (w:=w) (H:=H) hU huv hgap)
  have hcard := card_le_fiber_mul F V (U.card.choose (U.card/2):ℚ) hbound
  have hT : T.card = Fintype.card α-U.card := by
    simp [T,Finset.card_sdiff]
  have hV : V.card+1=T.card := by simpa [V] using Finset.card_erase_add_one hTx
  have hUle : U.card≤Fintype.card α := Finset.card_le_univ U
  have hN : Fintype.card α=V.card+U.card+1 := by omega
  change density F≤p ((U.card+1)/2)/2
  calc
    density F ≤ (2:ℚ)^V.card*(U.card.choose (U.card/2):ℚ)/2^(Fintype.card α) := by
      unfold density
      exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = binomProb U.card (U.card/2)/2 := by
      rw [hN,pow_succ,pow_add]
      unfold binomProb
      have hV0 : (2:ℚ)^V.card ≠ 0 := by positivity
      have hU0 : (2:ℚ)^U.card ≠ 0 := by positivity
      field_simp <;> ring
    _ ≤ p ((U.card+1)/2)/2 :=
      div_le_div_of_nonneg_right (binomProb_peak _ _) (by norm_num)

end WeightFibers
end ACZ

#print axioms ACZ.WeightFibers.traceOn_eq_iff
#print axioms ACZ.WeightFibers.weightedHeavyLight_density_le





