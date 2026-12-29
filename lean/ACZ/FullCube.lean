import ACZ.PivotGraph
import Mathlib.Tactic.Linarith

namespace ACZ

open scoped BigOperators
noncomputable section

/-- Possible binary affine coordinate functions on a full cube. -/
inductive CoordKind (ι : Type*) where
  | zero
  | one
  | pos (i : ι)
  | neg (i : ι)
  deriving DecidableEq

def kindVal {ι : Type*} [DecidableEq ι] (k : CoordKind ι) (s : Finset ι) : ℚ :=
  match k with
  | .zero => 0
  | .one => 1
  | .pos i => if i ∈ s then 1 else 0
  | .neg i => if i ∈ s then 0 else 1

theorem cube_affine_kind {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℚ) (a : ι → ℚ)
    (h : ∀ s : Finset ι, r + ∑ i ∈ s, a i = 0 ∨ r + ∑ i ∈ s, a i = 1) :
    ∃ k : CoordKind ι, ∀ s : Finset ι, r + ∑ i ∈ s, a i = kindVal k s := by
  have hr := h ∅
  simp at hr
  rcases hr with h0 | h1
  · subst r
    have ha : ∀ i, a i = 0 ∨ a i = 1 := by
      intro i
      simpa using h {i}
    by_cases hz : ∀ i, a i = 0
    · exact ⟨.zero, fun s => by simp [kindVal, hz]⟩
    · push_neg at hz
      obtain ⟨i, hi⟩ := hz
      have hai : a i = 1 := (ha i).resolve_left hi
      have haj : ∀ j, j ≠ i → a j = 0 := by
        intro j hj
        rcases ha j with hzero | hone
        · exact hzero
        · have hh := h ({j, i} : Finset ι)
          simp [hj, hai, hone] at hh
      refine ⟨.pos i, fun s => ?_⟩
      have hpoint : ∀ j, a j = if j = i then 1 else 0 := by
        intro j
        by_cases hj : j = i
        · subst j
          simp [hai]
        · simp [hj, haj j hj]
      simp only [zero_add, kindVal, hpoint, Finset.sum_ite_eq']
  · subst r
    have ha : ∀ i, a i = 0 ∨ a i = -1 := by
      intro i
      have hh := h {i}
      simp only [Finset.sum_singleton] at hh
      rcases hh with hz | ho
      · right; linarith
      · left; linarith
    by_cases hz : ∀ i, a i = 0
    · exact ⟨.one, fun s => by simp [kindVal, hz]⟩
    · push_neg at hz
      obtain ⟨i, hi⟩ := hz
      have hai : a i = -1 := (ha i).resolve_left hi
      have haj : ∀ j, j ≠ i → a j = 0 := by
        intro j hj
        rcases ha j with hzero | hneg
        · exact hzero
        · have hh := h ({j, i} : Finset ι)
          simp [hj, hai, hneg] at hh
          norm_num at hh
      refine ⟨.neg i, fun s => ?_⟩
      have hpoint : ∀ j, a j = if j = i then -1 else 0 := by
        intro j
        by_cases hj : j = i
        · subst j
          simp [hai]
        · simp [hj, haj j hj]
      simp only [kindVal, hpoint, Finset.sum_ite_eq']
      by_cases h : i ∈ s <;> simp [h]

theorem kind_eq_pos {ι : Type*} [DecidableEq ι]
    (k : CoordKind ι) (i : ι)
    (h : ∀ s : Finset ι, kindVal k s = bitVec s i) : k = .pos i := by
  cases k with
  | zero => have hh := h {i}; simp [kindVal, bitVec] at hh
  | one => have hh := h ∅; simp [kindVal, bitVec] at hh
  | pos j =>
    have hh := h {i}
    by_cases hji : j = i
    · subst j; rfl
    · simp [kindVal, bitVec, hji] at hh
  | neg j => have hh := h ∅; simp [kindVal, bitVec] at hh

def modeledSet {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (k : α → CoordKind ι) (s : Finset ι) : Finset α :=
  Finset.univ.filter (fun t => kindVal (k t) s = 1)

def modeledFamily {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (k : α → CoordKind ι) : Finset (Finset α) :=
  Finset.univ.image (modeledSet k)

structure FullCubeModel {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (Finset α)) where
  d : ℕ
  kind : α → CoordKind (Fin d)
  pivot : Fin d ↪ α
  pivot_kind : ∀ i, kind (pivot i) = .pos i
  members : A = modeledFamily kind

theorem CoordChart.model_bitVec {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a₀ : Finset α) (s : Finset (Fin (Module.finrank ℚ U))) (t : α) :
    C.model a₀ (bitVec s) t = C.intercept a₀ t + ∑ i ∈ s, C.coeff t i := by
  unfold CoordChart.model
  congr 1
  have hh := dot_bitVec_eq_sum s (C.coeff t)
  simpa [dot, mul_comm] using hh

/-- A full-cardinality affine projection of an actual family yields
    a genuine model by constant variables and complementary copies. -/
theorem fullCube_model_of_card {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} (a₀ : Finset α)
    (hcard : A.card = 2 ^ Module.finrank ℚ (direction A a₀)) :
    Nonempty (FullCubeModel A) := by
  classical
  let U := direction A a₀
  let d := Module.finrank ℚ U
  obtain ⟨C⟩ := exists_coordChart U Finset.univ (by
    intro u _ hz
    funext a
    exact hz a (Finset.mem_univ a))
  have hfull : C.projectFamily A = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [C.card_projectFamily a₀, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, hcard]
  have hkind : ∀ t : α, ∃ k : CoordKind (Fin d), ∀ s : Finset (Fin d),
      C.intercept a₀ t + ∑ i ∈ s, C.coeff t i = kindVal k s := by
    intro t
    apply cube_affine_kind
    intro s
    apply C.binary_model a₀ s _ t
    rw [hfull]
    exact Finset.mem_univ _
  choose k hk using hkind
  have hmodel : ∀ a ∈ A, modeledSet k (C.project a) = a := by
    intro a ha
    ext t
    have ht := congrFun (C.model_actual a₀ ha) t
    rw [C.model_bitVec, hk] at ht
    simp [modeledSet, ht, bitVec]
  refine ⟨⟨d, k, C.pivot, ?_, ?_⟩⟩
  · intro i
    apply kind_eq_pos
    intro s
    rw [← hk, ← C.model_bitVec, C.model_pivot]
  · ext a
    constructor
    · intro ha
      exact Finset.mem_image.mpr ⟨C.project a, Finset.mem_univ _, hmodel a ha⟩
    · intro ha
      obtain ⟨s, _, heq⟩ := Finset.mem_image.mp ha
      have hs : s ∈ C.projectFamily A := by
        rw [hfull]
        exact Finset.mem_univ _
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      rw [hmodel b hb] at heq
      exact heq ▸ hb

end
end ACZ

#print axioms ACZ.cube_affine_kind
#print axioms ACZ.fullCube_model_of_card
