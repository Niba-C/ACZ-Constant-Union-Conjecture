import ACZ.AffineBits
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.Field.Basic

namespace ACZ

open scoped BigOperators

/-- Evaluation of a finite family of rational row vectors. -/
def rowMap {ι σ : Type*} [Fintype ι] (r : σ → ι → ℚ) :
    (ι → ℚ) →ₗ[ℚ] (σ → ℚ) where
  toFun x s := dot x (r s)
  map_add' x y := by
    funext s
    exact dot_add_left x y (r s)
  map_smul' c x := by
    funext s
    exact (dotRight (r s)).map_smul c x

@[simp] theorem rowMap_apply {ι σ : Type*} [Fintype ι]
    (r : σ → ι → ℚ) (x : ι → ℚ) (s : σ) : rowMap r x s = dot x (r s) := rfl

theorem rowMap_subfamily_injective {ι σ κ : Type*} [Fintype ι]
    (r : σ → ι → ℚ) (a : κ → σ)
    (hspan : Submodule.span ℚ (Set.range (r ∘ a)) =
      Submodule.span ℚ (Set.range r))
    (hr : Function.Injective (rowMap r)) :
    Function.Injective (rowMap (r ∘ a)) := by
  intro x y hxy
  have hk : Submodule.span ℚ (Set.range (r ∘ a)) ≤
      LinearMap.ker (dotRight (x - y)) := by
    apply Submodule.span_le.mpr
    rintro z ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    change dot (r (a j)) (x - y) = 0
    rw [dot_comm, dot_sub_left]
    exact sub_eq_zero.mpr (congrFun hxy j)
  rw [hspan] at hk
  apply hr
  funext s
  have hz : dot (r s) (x - y) = 0 :=
    LinearMap.mem_ker.mp (hk (Submodule.subset_span ⟨s, rfl⟩))
  rw [dot_comm, dot_sub_left, sub_eq_zero] at hz
  exact hz

/-- The minor obtained by selecting a square list of rows. -/
def rowMinor {ι σ : Type*} (r : σ → ι → ℚ) (p : ι → σ) : Matrix ι ι ℚ :=
  fun i j => r (p i) j

theorem exists_nonzero_rowMinor {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] (r : σ → ι → ℚ)
    (hr : Function.Injective (rowMap r)) :
    ∃ p : ι → σ, (rowMinor r p).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ r
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hinj := rowMap_subfamily_injective r a hspan hr
  have hk_le : Fintype.card κ ≤ Fintype.card ι := by
    simpa using hli.fintype_card_le_finrank
  have hi_le : Fintype.card ι ≤ Fintype.card κ := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  let e : ι ≃ κ := Fintype.equivOfCardEq (Nat.le_antisymm hi_le hk_le)
  let p : ι → σ := a ∘ e
  have hb : LinearIndependent ℚ (fun i : ι => r (p i)) := by
    exact hli.comp e e.injective
  have hn : (rowMinor r p).Nonsingular :=
    Matrix.Nonsingular.of_linearIndependent_row hb
  exact ⟨p, Matrix.nonsingular_iff_det_ne_zero.mp hn⟩

/-- Maximal determinant controls replacement of any single row. -/
theorem exists_max_rowMinor {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] (r : σ → ι → ℚ)
    (hr : Function.Injective (rowMap r)) :
    ∃ p : ι → σ, Function.Injective p ∧ (rowMinor r p).det ≠ 0 ∧
      ∀ q : ι → σ, |(rowMinor r q).det| ≤ |(rowMinor r p).det| := by
  classical
  obtain ⟨p₀, hp₀⟩ := exists_nonzero_rowMinor r hr
  obtain ⟨p, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (ι → σ)) (fun q => |(rowMinor r q).det|)
    ⟨p₀, Finset.mem_univ _⟩
  have hm : ∀ q : ι → σ, |(rowMinor r q).det| ≤ |(rowMinor r p).det| :=
    fun q => hmax q (Finset.mem_univ q)
  have hp : (rowMinor r p).det ≠ 0 := by
    intro hz
    have hpos := abs_pos.mpr hp₀
    have hle := hm p₀
    rw [hz, abs_zero] at hle
    exact (not_lt_of_ge hle) hpos
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hrow : rowMinor r p i = rowMinor r p j := by
      funext t
      simp [rowMinor, hij]
    exact hp (Matrix.det_zero_of_row_eq hne hrow)
  exact ⟨p, hp_inj, hp, hm⟩

theorem mulVec_cramer_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (hM : M.det ≠ 0) (y : ι → ℚ) :
    M.mulVec (fun j => M.cramer y j / M.det) = y := by
  funext i
  have h := congrFun (Matrix.mulVec_cramer M y) i
  change ∑ j, M i j * M.cramer y j = M.det * y i at h
  change ∑ j, M i j * (M.cramer y j / M.det) = y i
  calc
    (∑ j, M i j * (M.cramer y j / M.det)) =
        (∑ j, M i j * M.cramer y j) * (M.det)⁻¹ := by
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    _ = y i := by
      rw [h]
      calc
        M.det * y i * M.det⁻¹ = y i * (M.det * M.det⁻¹) := by ac_rfl
        _ = y i := by rw [mul_inv_cancel₀ hM, mul_one]

/-- Interpolate an arbitrary row from the selected independent rows. -/
noncomputable def rowCoeffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (v : ι → ℚ) (i : ι) : ℚ :=
  M.transpose.cramer v i / M.det

theorem rowCoeffs_reconstruct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (hM : M.det ≠ 0) (v : ι → ℚ) (j : ι) :
    v j = ∑ i, rowCoeffs M v i * M i j := by
  have hh := mulVec_cramer_div M.transpose (by rwa [Matrix.det_transpose]) v
  have hj := congrFun hh j
  change ∑ i, M i j * (M.transpose.cramer v i / M.transpose.det) = v j at hj
  rw [Matrix.det_transpose] at hj
  simpa [rowCoeffs, mul_comm] using hj.symm

theorem minor_updateRow {ι σ : Type*} [DecidableEq ι]
    (r : σ → ι → ℚ) (p : ι → σ) (i : ι) (s : σ) :
    rowMinor r (Function.update p i s) = (rowMinor r p).updateRow i (r s) := by
  ext j k
  rw [Matrix.updateRow_apply]
  change r (Function.update p i s j) k = if j = i then r s k else r (p j) k
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update, h]

theorem rowCoeffs_bound {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (r : σ → ι → ℚ) (p : ι → σ) (hp : (rowMinor r p).det ≠ 0)
    (hm : ∀ q : ι → σ, |(rowMinor r q).det| ≤ |(rowMinor r p).det|)
    (s : σ) (i : ι) : |rowCoeffs (rowMinor r p) (r s) i| ≤ 1 := by
  have hn := hm (Function.update p i s)
  rw [minor_updateRow] at hn
  change |(rowMinor r p).transpose.cramer (r s) i / (rowMinor r p).det| ≤ 1
  rw [Matrix.cramer_transpose_apply, abs_div]
  exact (div_le_one (abs_pos.mpr hp)).mpr hn

end ACZ

#print axioms ACZ.exists_max_rowMinor
#print axioms ACZ.rowCoeffs_reconstruct
#print axioms ACZ.rowCoeffs_bound
