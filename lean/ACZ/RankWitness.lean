import ACZ.Pivots

namespace ACZ
open scoped BigOperators
noncomputable section

/-- Additional rank witnesses for the equality analysis; the frozen upper theorem is untouched. -/
theorem exists_pivotCertificate_rankWitness {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) {A B : Finset (Finset α)}
    (hnA : A.Nonempty) (hnB : B.Nonempty) (h : ExactCross l A B) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B, ∃ C : PivotCertificate l A B,
      C.d = Module.finrank ℚ (direction A a₀) ∧
      C.e = Module.finrank ℚ (direction B b₀) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hnA
  obtain ⟨b₀, hb₀⟩ := hnB
  let U := direction A a₀
  let V := direction B b₀
  obtain ⟨CA⟩ := exists_coordChart U Finset.univ (by
    intro u _ hz
    funext a
    exact hz a (Finset.mem_univ a))
  let I : Finset α := CA.indexSet
  let S : Finset α := Finset.univ \ I
  have horth : ∀ u ∈ U, ∀ v ∈ V, dot u v = 0 := by
    intro u hu v hv
    exact cross_direction_orthogonal h ha₀ hb₀ hu hv
  obtain ⟨CB⟩ := exists_coordChart V S (complement_separates U V CA horth)
  let J : Finset α := CB.indexSet
  let K : Finset α := S \ J
  let d := Module.finrank ℚ U
  let e := Module.finrank ℚ V
  let EA := CA.projectFamily A
  let EB := CB.projectFamily B
  have hJ : J ⊆ S := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    exact CB.pivot_mem i
  have hIcard : I.card = d := by simp [I, CoordChart.indexSet, d]
  have hJcard : J.card = e := by simp [J, CoordChart.indexSet, e]
  have hd : d + e + K.card = Fintype.card α := by
    simpa [S, K, hIcard, hJcard] using card_three_parts I J hJ
  have hid : ∀ (x : Fin d → ℚ) (y : Fin e → ℚ),
      (∑ i, x i * CB.model b₀ y (CA.pivot i)) +
      (∑ j, CA.model a₀ x (CB.pivot j) * y j) +
      (∑ t ∈ K, CA.model a₀ x t * CB.model b₀ y t) = (l : ℚ) := by
    intro x y
    obtain ⟨u, hu, hA, _⟩ := CA.model_exists a₀ x
    obtain ⟨v, hv, hB, _⟩ := CB.model_exists b₀ y
    have hh := cross_affine_identity h ha₀ hb₀ hu hv
    rw [← hA, ← hB] at hh
    have hi :
        (∑ t ∈ I, CA.model a₀ x t * CB.model b₀ y t) =
          ∑ i, x i * CB.model b₀ y (CA.pivot i) := by
      change (∑ t ∈ Finset.univ.map CA.pivot,
        CA.model a₀ x t * CB.model b₀ y t) = _
      rw [Finset.sum_map]
      simp only [CA.model_pivot] <;> rfl
    have hj :
        (∑ t ∈ J, CA.model a₀ x t * CB.model b₀ y t) =
          ∑ j, CA.model a₀ x (CB.pivot j) * y j := by
      change (∑ t ∈ Finset.univ.map CB.pivot,
        CA.model a₀ x t * CB.model b₀ y t) = _
      rw [Finset.sum_map]
      simp only [CB.model_pivot] <;> rfl
    calc
      (∑ i, x i * CB.model b₀ y (CA.pivot i)) +
          (∑ j, CA.model a₀ x (CB.pivot j) * y j) +
          (∑ t ∈ K, CA.model a₀ x t * CB.model b₀ y t) =
        dot (CA.model a₀ x) (CB.model b₀ y) := by
          rw [← hi, ← hj]
          exact sum_three_parts I J hJ _
      _ = (l : ℚ) := hh
  have hres : ∑ t ∈ K, CA.intercept a₀ t * CB.intercept b₀ t = (l : ℚ) := by
    have hh := hid (fun _ => 0) (fun _ => 0)
    simpa [CoordChart.model] using hh
  have hK : K.Nonempty := by
    by_contra hn
    have h0 : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [h0, Finset.sum_empty] at hres
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)) hres.symm
  let C : PivotCertificate l A B := {
    d := d
    e := e
    K := K
    EA := EA
    EB := EB
    cardEA := CA.card_projectFamily a₀
    cardEB := CB.card_projectFamily b₀
    dimension := hd
    nonemptyK := hK
    spanA := CA.project_spans a₀ ha₀
    spanB := CB.project_spans b₀ hb₀
    r := CA.intercept a₀
    s := CB.intercept b₀
    a := CA.coeff
    b := CB.coeff
    f0 := fun j => CA.intercept a₀ (CB.pivot j)
    f := fun j => CA.coeff (CB.pivot j)
    g0 := fun i => CB.intercept b₀ (CA.pivot i)
    g := fun i => CB.coeff (CA.pivot i)
    boundA := fun t _ i => CA.bound t (Finset.mem_univ t) i
    boundB := fun t ht j => CB.bound t (Finset.mem_sdiff.mp ht).1 j
    binaryA := fun t x hx => CA.binary_model a₀ x hx t
    binaryB := fun t y hy => CB.binary_model b₀ y hy t
    binaryF := fun j x hx => CA.binary_model a₀ x hx (CB.pivot j)
    binaryG := fun i y hy => CB.binary_model b₀ y hy (CA.pivot i)
    identity := hid
    residual := hres
  }
  exact ⟨a₀, ha₀, b₀, hb₀, C, rfl, rfl⟩

end
end ACZ

#print axioms ACZ.exists_pivotCertificate_rankWitness
