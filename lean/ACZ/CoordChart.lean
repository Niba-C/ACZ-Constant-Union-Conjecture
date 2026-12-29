import ACZ.RowPivots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

namespace ACZ

open scoped BigOperators

noncomputable section

/-- A coordinate chart for a genuine rational subspace.
    Eligible coordinates are S; the interpolation bound is needed only on S.
    Reconstruction is on the entire ambient ground. -/
structure CoordChart {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℚ (α → ℚ)) (S : Finset α) where
  pivot : Fin (Module.finrank ℚ U) ↪ α
  pivot_mem : ∀ i, pivot i ∈ S
  coeff : α → Fin (Module.finrank ℚ U) → ℚ
  bound : ∀ a ∈ S, ∀ i, |coeff a i| ≤ 1
  reconstruct : ∀ u ∈ U, ∀ a, u a = ∑ i, coeff a i * u (pivot i)
  solve : ∀ x : Fin (Module.finrank ℚ U) → ℚ,
    ∃ u : α → ℚ, u ∈ U ∧ ∀ i, u (pivot i) = x i

theorem basis_row_eval {α ι : Type*} [Fintype ι]
    {U : Submodule ℚ (α → ℚ)} (b : Module.Basis ι ℚ U) (u : U) (a : α) :
    dot (b.equivFun u) (fun j => (b j : α → ℚ) a) = (u : α → ℚ) a := by
  calc
    dot (b.equivFun u) (fun j => (b j : α → ℚ) a) =
        ((∑ j, b.equivFun u j • b j : U) : α → ℚ) a := by
      simp only [dot, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = (u : α → ℚ) a :=
      congrArg (fun w : U => (w : α → ℚ) a) (b.sum_equivFun u)

theorem exists_coordChart {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℚ (α → ℚ)) (S : Finset α)
    (hsep : ∀ u : α → ℚ, u ∈ U → (∀ a ∈ S, u a = 0) → u = 0) :
    Nonempty (CoordChart U S) := by
  classical
  let d := Module.finrank ℚ U
  let b : Module.Basis (Fin d) ℚ U := Module.finBasis ℚ U
  let rows : α → Fin d → ℚ := fun a j => (b j : α → ℚ) a
  let r : ↥S → Fin d → ℚ := fun a => rows a.val
  have hr : Function.Injective (rowMap r) := by
    intro x y hxy
    let ux : U := b.equivFun.symm x
    let uy : U := b.equivFun.symm y
    have hz : (ux : α → ℚ) - (uy : α → ℚ) = 0 := by
      apply hsep _ (U.sub_mem ux.property uy.property)
      intro a ha
      let a' : ↥S := ⟨a, ha⟩
      have hx : dot x (r a') = (ux : α → ℚ) a := by
        have h := basis_row_eval b ux a
        rw [show b.equivFun ux = x from b.equivFun.apply_symm_apply x] at h
        exact h
      have hy : dot y (r a') = (uy : α → ℚ) a := by
        have h := basis_row_eval b uy a
        rw [show b.equivFun uy = y from b.equivFun.apply_symm_apply y] at h
        exact h
      have hh : dot x (r a') = dot y (r a') := congrFun hxy a'
      change (ux : α → ℚ) a - (uy : α → ℚ) a = 0
      rw [← hx, ← hy, hh, sub_self]
    have hu : ux = uy := Subtype.ext (sub_eq_zero.mp hz)
    exact b.equivFun.symm.injective hu
  obtain ⟨p, hp_inj, hp, hm⟩ := exists_max_rowMinor r hr
  let pivot : Fin d ↪ α :=
    ⟨fun i => (p i).val, fun i j hij => hp_inj (Subtype.ext hij)⟩
  let M := rowMinor r p
  let coeff : α → Fin d → ℚ := fun a => rowCoeffs M (rows a)
  refine ⟨⟨pivot, ?_, coeff, ?_, ?_, ?_⟩⟩
  · intro i
    exact (p i).property
  · intro a ha i
    exact rowCoeffs_bound r p hp hm (⟨a, ha⟩ : ↥S) i
  · intro u hu a
    let u' : U := ⟨u, hu⟩
    have ha : dot (b.equivFun u') (rows a) = u a :=
      basis_row_eval b u' a
    rw [← ha]
    unfold dot
    calc
      (∑ j, b.equivFun u' j * rows a j) =
          ∑ j, b.equivFun u' j * ∑ i, coeff a i * M i j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [rowCoeffs_reconstruct M hp (rows a) j]
      _ = ∑ j, ∑ i, coeff a i * (b.equivFun u' j * M i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, ∑ j, coeff a i * (b.equivFun u' j * M i j) :=
        Finset.sum_comm
      _ = ∑ i, coeff a i * ∑ j, b.equivFun u' j * M i j := by
        simp only [Finset.mul_sum]
      _ = ∑ i, coeff a i * u (pivot i) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        exact basis_row_eval b u' (pivot i)
  · intro x
    let y : Fin d → ℚ := fun j => M.cramer x j / M.det
    let u' : U := b.equivFun.symm y
    refine ⟨(u' : α → ℚ), u'.property, ?_⟩
    intro i
    have hx : dot y (rows (pivot i)) = (u' : α → ℚ) (pivot i) := by
      have h := basis_row_eval b u' (pivot i)
      rw [show b.equivFun u' = y from b.equivFun.apply_symm_apply y] at h
      exact h
    have hh := congrFun (mulVec_cramer_div M hp x) i
    change ∑ j, M i j * y j = x i at hh
    rw [← hx]
    change ∑ j, y j * M i j = x i
    simpa [mul_comm] using hh

def CoordChart.indexSet {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℚ (α → ℚ)} {S : Finset α} (C : CoordChart U S) : Finset α :=
  Finset.univ.map C.pivot

theorem complement_separates {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Submodule ℚ (α → ℚ)) (C : CoordChart U Finset.univ)
    (horth : ∀ u ∈ U, ∀ v ∈ V, dot u v = 0) :
    ∀ v : α → ℚ, v ∈ V →
      (∀ a ∈ Finset.univ \ C.indexSet, v a = 0) → v = 0 := by
  classical
  intro v hv hz
  have hz' : ∀ a ∉ C.indexSet, v a = 0 := by
    intro a ha
    exact hz a (by simp [ha])
  funext a
  by_cases ha : a ∈ C.indexSet
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨u, hu, hsol⟩ := C.solve (Pi.single i (1 : ℚ))
    have he : ∑ t ∈ C.indexSet, u t * v t = dot u v := by
      unfold dot
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      rw [hz' t ht, mul_zero]
    rw [horth u hu v hv] at he
    change ∑ t ∈ Finset.univ.map C.pivot, u t * v t = 0 at he
    rw [Finset.sum_map] at he
    simp only [hsol] at he
    simpa [Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using he
  · exact hz' a ha

end
end ACZ

#print axioms ACZ.exists_coordChart
#print axioms ACZ.complement_separates
