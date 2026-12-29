import ACZ.WeightFibers

open scoped BigOperators

namespace ACZ
namespace WeightFibers

open RigidityFiber

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem powerset_pair (x y : α) (hxy : x≠y) :
    ({x,y}:Finset α).powerset =
      ({∅,{x},{y},{x,y}}:Finset (Finset α)) := by
  ext s
  simp only [Finset.mem_powerset,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    by_cases hx : x∈s <;> by_cases hy : y∈s
    · right; right; right
      ext a
      constructor
      · intro ha
        simpa using h ha
      · intro ha
        rcases Finset.mem_insert.mp ha with ha|ha
        · simpa [ha] using hx
        · have ha' := Finset.mem_singleton.mp ha
          simpa [ha'] using hy
    · right; left
      ext a
      simp only [Finset.mem_singleton]
      constructor
      · intro ha
        rcases Finset.mem_insert.mp (h ha) with ha'|ha'
        · exact ha'
        · exact (hy ((Finset.mem_singleton.mp ha') ▸ ha)).elim
      · intro ha
        simpa [ha] using hx
    · right; right; left
      ext a
      simp only [Finset.mem_singleton]
      constructor
      · intro ha
        rcases Finset.mem_insert.mp (h ha) with ha'|ha'
        · exact (hx (ha' ▸ ha)).elim
        · exact Finset.mem_singleton.mp ha'
      · intro ha
        simpa [ha] using hy
    · left
      ext a
      constructor
      · intro ha
        exfalso
        rcases Finset.mem_insert.mp (h ha) with ha'|ha'
        · exact hx (ha' ▸ ha)
        · exact hy ((Finset.mem_singleton.mp ha') ▸ ha)
      · intro ha
        simp at ha
  · rintro (rfl|rfl|rfl|rfl) <;> simp

theorem card_four_fibers (F : Finset (Finset α)) (x y : α) (hxy : x≠y) :
    F.card = (fiber F {x,y} ∅).card+(fiber F {x,y} {x}).card+
      (fiber F {x,y} {y}).card+(fiber F {x,y} {x,y}).card := by
  have h := card_eq_sum_fiber F ({x,y}:Finset α)
  rw [powerset_pair x y hxy] at h
  have h0 : (∅:Finset α)∉({{x},{y},{x,y}}:Finset (Finset α)) := by
    simp
    intro he
    have hmem : x∈({x,y}:Finset α) := Finset.mem_insert_self _ _
    rw [← he] at hmem
    simp at hmem
  have h1 : ({x}:Finset α)∉({{y},{x,y}}:Finset (Finset α)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · simpa using hxy
    · intro h'
      have hh := congrArg Finset.card h'
      simp [hxy] at hh
  have h2 : ({y}:Finset α)∉({{x,y}}:Finset (Finset α)) := by
    simp only [Finset.mem_singleton]
    intro h'
    have hh := congrArg Finset.card h'
    simp [hxy] at hh
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,
    Finset.sum_singleton] at h
  omega

/-- Actual four trace fibers for a noninteger heavy weight and a unit weight.
    The two middle fibers share a single short-interval antichain. -/
theorem weightedFractional_density_le {w : α→ℚ} {H : ℚ} {R : ℕ}
    (x y : α) (hxy : x≠y) (hxlo : 1/2<w x) (hxhi : w x<1)
    (hy : w y=1) (hwlo : ∀ i,1/2<w i) (hwhi : ∀ i,w i≤1)
    (hR : 5≤R) (hr : (R:ℚ)-1<H) :
    density (weightedLevel w H) ≤ (p R+p (R-1)+p (R-2))/4 := by
  let T : Finset α := {x,y}
  let U : Finset α := Finset.univ \ T
  let F := weightedLevel w H
  have hU : U=Finset.univ \ T := rfl
  have hp : ∀ i:U,0<w i.val := fun i=>by linarith [hwlo i.val]
  have hle : ∀ i:U,w i.val≤1 := fun i=>hwhi i.val
  have hsum0 : weightSum w (∅:Finset α)=0 := by simp [weightSum]
  have hsumx : weightSum w ({x}:Finset α)=w x := by simp [weightSum]
  have hsumy : weightSum w ({y}:Finset α)=1 := by simp [weightSum,hy]
  have hsumxy : weightSum w T=w x+1 := by simp [T,weightSum,hxy,hy]
  have huv : weightSum w ({x}:Finset α)<weightSum w ({y}:Finset α) := by
    rw [hsumx,hsumy]; exact hxhi
  have hgap : ∀ i:U,weightSum w ({y}:Finset α)-weightSum w ({x}:Finset α)<w i.val := by
    intro i
    rw [hsumx,hsumy]
    linarith [hwlo i.val]
  have h0 := fiber_card_le_rank (w:=w) (H:=H) (T:=T) (U:=U) (u:=∅) (R:=R)
    hU hp hle (by simpa [hsum0] using hr)
  have hmid := two_fibers_card_le_rank (w:=w) (H:=H) (T:=T) (U:=U) (u:={x}) (v:={y})
    (R:=R-1) hU huv hgap hle (by rw [hsumy,Nat.cast_sub (by omega : 1≤R)]; norm_num; linarith)
  have h11 := fiber_card_le_rank (w:=w) (H:=H) (T:=T) (U:=U) (u:=T) (R:=R-2)
    hU hp hle (by rw [hsumxy,Nat.cast_sub (by omega : 2≤R)]; norm_num; linarith)
  have hcard0 : (F.card:ℚ)=((fiber F T ∅).card:ℚ)+((fiber F T {x}).card:ℚ)+
      ((fiber F T {y}).card:ℚ)+((fiber F T T).card:ℚ) := by
    exact_mod_cast card_four_fibers F x y hxy
  have hcard : (F.card:ℚ) ≤ (2:ℚ)^U.card*(p R+p (R-1)+p (R-2)) := by
    calc
      _ = _ := hcard0
      _ ≤ (2:ℚ)^U.card*p R + (2:ℚ)^U.card*p (R-1) + (2:ℚ)^U.card*p (R-2) :=
        by linarith only [h0,hmid,h11]
      _ = _ := by ring
  have hTc : T.card=2 := by simp [T,hxy]
  have hN : Fintype.card α=U.card+2 := by
    have hUc : U.card=Fintype.card α-T.card := by simp [U,Finset.card_sdiff]
    have hh : T.card≤Fintype.card α := Finset.card_le_univ T
    omega
  calc
    density (weightedLevel w H) ≤
        (2:ℚ)^U.card*(p R+p (R-1)+p (R-2))/2^(Fintype.card α) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [hN,pow_add]
      have hn : (2:ℚ)^U.card≠0 := by positivity
      field_simp <;> ring

end WeightFibers
end ACZ

#print axioms ACZ.WeightFibers.weightedFractional_density_le


