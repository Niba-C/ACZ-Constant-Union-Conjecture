import ACZ.CoordChart
import Mathlib.Tactic.Ring

namespace ACZ

open scoped BigOperators
noncomputable section

def CoordChart.project {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a : Finset α) : Finset (Fin (Module.finrank ℚ U)) :=
  Finset.univ.filter fun j => C.pivot j ∈ a

def CoordChart.projectFamily {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (A : Finset (Finset α)) : Finset (Finset (Fin (Module.finrank ℚ U))) :=
  A.image C.project

@[simp] theorem CoordChart.bitVec_project {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a : Finset α) (j : Fin (Module.finrank ℚ U)) :
    bitVec (C.project a) j = bitVec a (C.pivot j) := by
  simp [bitVec, CoordChart.project]

def CoordChart.intercept {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a₀ : Finset α) (a : α) : ℚ :=
  bitVec a₀ a - ∑ j, C.coeff a j * bitVec a₀ (C.pivot j)

def CoordChart.model {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a₀ : Finset α) (x : Fin (Module.finrank ℚ U) → ℚ) (a : α) : ℚ :=
  C.intercept a₀ a + ∑ j, C.coeff a j * x j

theorem CoordChart.model_eq_add {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a₀ : Finset α) (x : Fin (Module.finrank ℚ U) → ℚ) (a : α) :
    C.model a₀ x a = bitVec a₀ a +
      ∑ j, C.coeff a j * (x j - bitVec a₀ (C.pivot j)) := by
  unfold CoordChart.model CoordChart.intercept
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem CoordChart.model_exists {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a₀ : Finset α) (x : Fin (Module.finrank ℚ U) → ℚ) :
    ∃ u : α → ℚ, u ∈ U ∧ C.model a₀ x = bitVec a₀ + u ∧
      ∀ j, u (C.pivot j) = x j - bitVec a₀ (C.pivot j) := by
  obtain ⟨u, hu, hsol⟩ := C.solve (fun j => x j - bitVec a₀ (C.pivot j))
  refine ⟨u, hu, ?_, hsol⟩
  funext a
  rw [C.model_eq_add]
  simp only [Pi.add_apply]
  rw [C.reconstruct u hu a]
  simp only [hsol]

theorem CoordChart.model_pivot {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S)
    (a₀ : Finset α) (x : Fin (Module.finrank ℚ U) → ℚ) (j : Fin (Module.finrank ℚ U)) :
    C.model a₀ x (C.pivot j) = x j := by
  obtain ⟨u, hu, hm, hs⟩ := C.model_exists a₀ x
  rw [hm]
  change bitVec a₀ (C.pivot j) + u (C.pivot j) = x j
  rw [hs]
  ring

theorem CoordChart.model_actual {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} (a₀ : Finset α) {S : Finset α}
    (C : CoordChart (direction A a₀) S) {a : Finset α} (ha : a ∈ A) :
    C.model a₀ (bitVec (C.project a)) = bitVec a := by
  funext t
  rw [C.model_eq_add]
  simp only [C.bitVec_project]
  have h := C.reconstruct (bitVec a - bitVec a₀)
    (difference_mem_direction A a₀ ha) t
  change bitVec a t - bitVec a₀ t =
    ∑ j, C.coeff t j * (bitVec a (C.pivot j) - bitVec a₀ (C.pivot j)) at h
  rw [← h]
  ring

theorem CoordChart.card_projectFamily {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} (a₀ : Finset α) {S : Finset α}
    (C : CoordChart (direction A a₀) S) :
    (C.projectFamily A).card = A.card := by
  unfold CoordChart.projectFamily
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  apply bitVec_injective
  rw [← C.model_actual a₀ ha, ← C.model_actual a₀ hb, hab]

theorem CoordChart.binary_model {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} (a₀ : Finset α) {S : Finset α}
    (C : CoordChart (direction A a₀) S) (s : Finset (Fin (Module.finrank ℚ (direction A a₀))))
    (hs : s ∈ C.projectFamily A) (t : α) :
    C.intercept a₀ t + ∑ i ∈ s, C.coeff t i = 0 ∨
      C.intercept a₀ t + ∑ i ∈ s, C.coeff t i = 1 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  have hh : C.intercept a₀ t + ∑ i ∈ C.project a, C.coeff t i = bitVec a t := by
    have h := congrFun (C.model_actual a₀ ha) t
    change C.intercept a₀ t + ∑ i, C.coeff t i * bitVec (C.project a) i = bitVec a t at h
    have h' := dot_bitVec_eq_sum (C.project a) (C.coeff t)
    unfold dot at h'
    rw [← h'] 
    simpa [mul_comm] using h
  rw [hh]
  by_cases ht : t ∈ a <;> simp [bitVec, ht]

def CoordChart.projLin {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S) :
    (α → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ U) → ℚ) where
  toFun u j := u (C.pivot j)
  map_add' x y := rfl
  map_smul' a x := rfl

theorem CoordChart.project_spans {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} (a₀ : Finset α) (ha₀ : a₀ ∈ A) {S : Finset α}
    (C : CoordChart (direction A a₀) S) :
    ∀ (c : ℚ) (v : Fin (Module.finrank ℚ (direction A a₀)) → ℚ),
      (∀ s ∈ C.projectFamily A, c + ∑ i ∈ s, v i = 0) →
        c = 0 ∧ ∀ i, v i = 0 := by
  classical
  intro c v hz
  let L : (α → ℚ) →ₗ[ℚ] ℚ := (dotRight v).comp C.projLin
  have hL : ∀ a : Finset α, L (bitVec a) = ∑ i ∈ C.project a, v i := by
    intro a
    have h : C.projLin (bitVec a) = bitVec (C.project a) := by
      funext i
      exact (C.bitVec_project a i).symm
    change dot (C.projLin (bitVec a)) v = _
    rw [h, dot_bitVec_eq_sum]
  have hker : direction A a₀ ≤ LinearMap.ker L := by
    apply direction_le_ker
    intro a ha
    have h1 := hz (C.project a) (Finset.mem_image_of_mem C.project ha)
    have h0 := hz (C.project a₀) (Finset.mem_image_of_mem C.project ha₀)
    rw [map_sub, hL, hL]
    exact sub_eq_zero.mpr (add_left_cancel (h1.trans h0.symm))
  have hv0 : ∀ i, v i = 0 := by
    intro i
    obtain ⟨u, hu, hs⟩ := C.solve (Pi.single i (1 : ℚ))
    have hh : L u = 0 := LinearMap.mem_ker.mp (hker hu)
    change (∑ j, u (C.pivot j) * v j) = 0 at hh
    simp only [hs] at hh
    simpa [Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using hh
  have hc := hz (C.project a₀) (Finset.mem_image_of_mem C.project ha₀)
  exact ⟨by simpa [hv0] using hc, hv0⟩

end
end ACZ

#print axioms ACZ.CoordChart.model_actual
#print axioms ACZ.CoordChart.card_projectFamily
#print axioms ACZ.CoordChart.project_spans
