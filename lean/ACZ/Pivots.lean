import ACZ.PivotGraph

namespace ACZ

open scoped BigOperators
noncomputable section

/-- The data extracted from the *actual* cross-intersecting families.
    Its existence is proved below; there are no certificate hypotheses
    in the eventual upper-bound theorem. -/
structure PivotCertificate {α : Type*} [Fintype α] [DecidableEq α]
    (l : ℕ) (A B : Finset (Finset α)) where
  d : ℕ
  e : ℕ
  K : Finset α
  EA : Finset (Finset (Fin d))
  EB : Finset (Finset (Fin e))
  cardEA : EA.card = A.card
  cardEB : EB.card = B.card
  dimension : d + e + K.card = Fintype.card α
  nonemptyK : K.Nonempty
  spanA : ∀ (c : ℚ) (v : Fin d → ℚ),
    (∀ s ∈ EA, c + ∑ i ∈ s, v i = 0) → c = 0 ∧ ∀ i, v i = 0
  spanB : ∀ (c : ℚ) (v : Fin e → ℚ),
    (∀ s ∈ EB, c + ∑ i ∈ s, v i = 0) → c = 0 ∧ ∀ i, v i = 0
  r : α → ℚ
  s : α → ℚ
  a : α → Fin d → ℚ
  b : α → Fin e → ℚ
  f0 : Fin e → ℚ
  f : Fin e → Fin d → ℚ
  g0 : Fin d → ℚ
  g : Fin d → Fin e → ℚ
  boundA : ∀ t ∈ K, ∀ i, |a t i| ≤ 1
  boundB : ∀ t ∈ K, ∀ j, |b t j| ≤ 1
  binaryA : ∀ t : α, ∀ x ∈ EA,
    r t + ∑ i ∈ x, a t i = 0 ∨ r t + ∑ i ∈ x, a t i = 1
  binaryB : ∀ t : α, ∀ y ∈ EB,
    s t + ∑ j ∈ y, b t j = 0 ∨ s t + ∑ j ∈ y, b t j = 1
  binaryF : ∀ j, ∀ x ∈ EA,
    f0 j + ∑ i ∈ x, f j i = 0 ∨ f0 j + ∑ i ∈ x, f j i = 1
  binaryG : ∀ i, ∀ y ∈ EB,
    g0 i + ∑ j ∈ y, g i j = 0 ∨ g0 i + ∑ j ∈ y, g i j = 1
  identity : ∀ (x : Fin d → ℚ) (y : Fin e → ℚ),
    (∑ i, x i * (g0 i + ∑ j, g i j * y j)) +
    (∑ j, (f0 j + ∑ i, f j i * x i) * y j) +
    (∑ t ∈ K, (r t + ∑ i, a t i * x i) *
      (s t + ∑ j, b t j * y j)) = (l : ℚ)
  residual : ∑ t ∈ K, r t * s t = (l : ℚ)

theorem sum_three_parts {α : Type*} [Fintype α] [DecidableEq α]
    (I J : Finset α) (hJ : J ⊆ Finset.univ \ I) (w : α → ℚ) :
    (∑ t ∈ I, w t) + (∑ t ∈ J, w t) +
      (∑ t ∈ (Finset.univ \ I) \ J, w t) = ∑ t : α, w t := by
  have h1 := Finset.sum_sdiff (Finset.subset_univ I) (f := w)
  have h2 := Finset.sum_sdiff hJ (f := w)
  rw [← h1, ← h2]
  ac_rfl

theorem card_three_parts {α : Type*} [Fintype α] [DecidableEq α]
    (I J : Finset α) (hJ : J ⊆ Finset.univ \ I) :
    I.card + J.card + ((Finset.univ \ I) \ J).card = Fintype.card α := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  have h2 := Finset.card_sdiff_add_card_eq_card hJ
  rw [Finset.card_univ] at h1
  omega

theorem exists_pivotCertificate {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 0 < l) {A B : Finset (Finset α)}
    (hnA : A.Nonempty) (hnB : B.Nonempty) (h : ExactCross l A B) :
    Nonempty (PivotCertificate l A B) := by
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
  refine ⟨{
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
  }⟩

end
end ACZ

#print axioms ACZ.exists_pivotCertificate
