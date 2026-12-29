import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite cube conditioning on traces, independent of the analytic estimates. -/

open Finset
namespace ACZ
namespace RigidityFiber

variable {α : Type*} [DecidableEq α]

def fiber (F : Finset (Finset α)) (T u : Finset α) : Finset (Finset α) :=
  F.filter (fun s => s ∩ T = u)

@[simp] theorem mem_fiber {F : Finset (Finset α)} {T u s : Finset α} :
    s ∈ fiber F T u ↔ s ∈ F ∧ s ∩ T = u := by
  simp [fiber]

theorem trace_split_injective (T : Finset α) :
    Function.Injective (fun s : Finset α => (s ∩ T, s \ T)) := by
  intro s t h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  ext a
  by_cases ha : a ∈ T
  · have he := congrArg (fun u : Finset α => a ∈ u) h₁
    simpa [ha] using iff_of_eq he
  · have he := congrArg (fun u : Finset α => a ∈ u) h₂
    simpa [ha] using iff_of_eq he

theorem fiber_sdiff_inj (F : Finset (Finset α)) (T u : Finset α) :
    Set.InjOn (fun s : Finset α => s \ T) (fiber F T u : Set (Finset α)) := by
  intro s hs t ht h
  have hs' := (mem_fiber.mp (show s ∈ fiber F T u from hs)).2
  have ht' := (mem_fiber.mp (show t ∈ fiber F T u from ht)).2
  exact trace_split_injective T (Prod.ext (hs'.trans ht'.symm) h)

theorem card_fiber_image (F : Finset (Finset α)) (T u : Finset α) :
    ((fiber F T u).image (fun s => s \ T)).card = (fiber F T u).card :=
  Finset.card_image_of_injOn (fiber_sdiff_inj F T u)

theorem card_eq_sum_fiber (F : Finset (Finset α)) (T : Finset α) :
    F.card = ∑ u ∈ T.powerset, (fiber F T u).card := by
  exact Finset.card_eq_sum_card_fiberwise (f := fun s : Finset α => s ∩ T)
    (by
      intro s hs
      exact Finset.mem_powerset.mpr Finset.inter_subset_right)

theorem card_le_fiber_mul (F : Finset (Finset α)) (T : Finset α) (C : ℚ)
    (h : ∀ u ∈ T.powerset, ((fiber F T u).card : ℚ) ≤ C) :
    (F.card : ℚ) ≤ (2 : ℚ)^T.card * C := by
  calc
    (F.card : ℚ) = ∑ u ∈ T.powerset, ((fiber F T u).card : ℚ) := by
      rw [card_eq_sum_fiber F T, Nat.cast_sum]
    _ ≤ ∑ u ∈ T.powerset, C := Finset.sum_le_sum h
    _ = (2 : ℚ)^T.card * C := by
      simp [nsmul_eq_mul, Finset.card_powerset]

theorem card_le_split (F P Q : Finset (Finset α)) (T : Finset α)
    (hP : ∀ s ∈ F, s ∩ T ∈ P)
    (hQ : ∀ s ∈ F, s \ T ∈ Q) :
    F.card ≤ P.card * Q.card := by
  have h := Finset.card_le_card_of_injOn
    (t := P ×ˢ Q) (fun s : Finset α => (s ∩ T, s \ T))
    (by
      intro s hs
      exact Finset.mem_product.mpr ⟨hP s hs, hQ s hs⟩)
    (trace_split_injective T).injOn
  simpa using h

/-- A rank slice over a subcube of an ambient finite set. -/
theorem card_rank_slice_le (F : Finset (Finset α)) (T U : Finset α) (k : ℕ)
    (hsub : ∀ s ∈ F, s ⊆ U)
    (hrank : ∀ s ∈ F, (s ∩ T).card = k) :
    F.card ≤ Nat.choose T.card k * 2^(U \ T).card := by
  have h := card_le_split F (T.powersetCard k) ((U \ T).powerset) T
    (fun s hs => Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hrank s hs⟩)
    (fun s hs => Finset.mem_powerset.mpr (by
      intro a ha
      exact Finset.mem_sdiff.mpr
        ⟨hsub s hs (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩))
  simpa using h

/-- Two prescribed ranks, with the second rank on the complement in U. -/
theorem card_two_ranks_le (F : Finset (Finset α)) (T U : Finset α) (k l : ℕ)
    (hsub : ∀ s ∈ F, s ⊆ U)
    (h₁ : ∀ s ∈ F, (s ∩ T).card = k)
    (h₂ : ∀ s ∈ F, (s \ T).card = l) :
    F.card ≤ Nat.choose T.card k * Nat.choose (U \ T).card l := by
  have h := card_le_split F (T.powersetCard k) ((U \ T).powersetCard l) T
    (fun s hs => Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h₁ s hs⟩)
    (fun s hs => Finset.mem_powersetCard.mpr ⟨by
      intro a ha
      exact Finset.mem_sdiff.mpr
        ⟨hsub s hs (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩,
      h₂ s hs⟩)
  simpa using h

theorem card_fiber_rank_slice_le (F : Finset (Finset α)) (C u T U : Finset α)
    (k : ℕ)
    (hsub : ∀ s ∈ fiber F C u, s \ C ⊆ U)
    (hrank : ∀ s ∈ fiber F C u, ((s \ C) ∩ T).card = k) :
    (fiber F C u).card ≤ Nat.choose T.card k * 2^(U \ T).card := by
  rw [← card_fiber_image F C u]
  apply card_rank_slice_le
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact hsub s hs
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact hrank s hs

theorem card_fiber_two_ranks_le (F : Finset (Finset α)) (C u T U : Finset α)
    (k l : ℕ)
    (hsub : ∀ s ∈ fiber F C u, s \ C ⊆ U)
    (h₁ : ∀ s ∈ fiber F C u, ((s \ C) ∩ T).card = k)
    (h₂ : ∀ s ∈ fiber F C u, ((s \ C) \ T).card = l) :
    (fiber F C u).card ≤ Nat.choose T.card k * Nat.choose (U \ T).card l := by
  rw [← card_fiber_image F C u]
  apply card_two_ranks_le
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact hsub s hs
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact h₁ s hs
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact h₂ s hs

#print axioms trace_split_injective
#print axioms card_le_fiber_mul
#print axioms card_fiber_two_ranks_le

end RigidityFiber
end ACZ
