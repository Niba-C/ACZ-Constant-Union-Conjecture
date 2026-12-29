import ACZ.RigidityFiber
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace ACZ
namespace Rigidity

variable {α : Type*} [DecidableEq α]

def bit (s : Finset α) (i : α) : ℚ := if i ∈ s then 1 else 0

def affVal (r : ℚ) (a : α → ℚ) (s : Finset α) : ℚ :=
  r + ∑ i ∈ s, a i

def AffineBinary (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ) : Prop :=
  ∀ s ∈ E, affVal r a s = 0 ∨ affVal r a s = 1

def AffineSpans (E : Finset (Finset α)) : Prop :=
  ∀ (r : ℚ) (a : α → ℚ), (∀ s ∈ E, affVal r a s = 0) →
    r = 0 ∧ a = 0

theorem binary_eq_bit {v : ℚ} (h : v = 0 ∨ v = 1) :
    (if v = 1 then (1 : ℚ) else 0) = v := by
  rcases h with h | h <;> simp [h]

theorem bit_eq_zero_or_one (s : Finset α) (i : α) :
    bit s i = 0 ∨ bit s i = 1 := by
  by_cases h : i ∈ s <;> simp [bit, h]

@[simp] theorem bit_mem {s : Finset α} {i : α} (h : i ∈ s) : bit s i = 1 := by
  simp [bit, h]

@[simp] theorem bit_notMem {s : Finset α} {i : α} (h : i ∉ s) : bit s i = 0 := by
  simp [bit, h]

theorem sum_bit_eq [Fintype α] (s : Finset α) (a : α → ℚ) :
    ∑ i : α, a i * bit s i = ∑ i ∈ s, a i := by
  classical
  have h : (Finset.univ.filter fun i : α => i ∈ s) = s := by ext; simp
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i : α => i ∈ s), a i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hs : i ∈ s <;> simp [bit, hs]
    _ = _ := by rw [h]

/-- Flip a specified collection of bits. -/
def flip (N s : Finset α) : Finset α := (s \ N) ∪ (N \ s)

theorem flip_involutive (N : Finset α) : Function.Involutive (flip N) := by
  intro s
  ext i
  by_cases hi : i ∈ N <;> simp [flip, hi]

theorem flip_injective (N : Finset α) : Function.Injective (flip N) :=
  (flip_involutive N).injective

theorem bit_flip (N s : Finset α) (i : α) :
    bit (flip N s) i = if i ∈ N then 1 - bit s i else bit s i := by
  by_cases hn : i ∈ N <;> by_cases hs : i ∈ s <;>
    simp [flip, bit, hn, hs]

def base (a : α → ℚ) : Option α → ℚ
  | none => 0
  | some i => a i

def eqCoef (a : α → ℚ) : Option α → ℚ
  | none => 1
  | some i => -a i

def orient (r : ℚ) : ℚ := if 0 ≤ r then 1 else -1

def signed (r : ℚ) (a : α → ℚ) (i : Option α) : ℚ := orient r * eqCoef a i

def wNorm (r : ℚ) (a : α → ℚ) (i : Option α) : ℚ := |signed r a i|

theorem orient_mul_self (r : ℚ) : orient r * r = |r| := by
  by_cases h : 0 ≤ r
  · simp [orient, h, abs_of_nonneg h]
  · have h' : r ≤ 0 := le_of_lt (lt_of_not_ge h)
    simp [orient, h, abs_of_nonpos h']

theorem wNorm_none (r : ℚ) (a : α → ℚ) : wNorm r a none = 1 := by
  by_cases h : 0 ≤ r <;> simp [wNorm, signed, orient, eqCoef, h]

theorem wNorm_some (r : ℚ) (a : α → ℚ) (i : α) :
    wNorm r a (some i) = |a i| := by
  by_cases h : 0 ≤ r <;> simp [wNorm, signed, orient, eqCoef, h]

def someEmb : α ↪ Option α := ⟨some, fun _ _ h => Option.some.inj h⟩

/-- The added bit is exactly the value of the binary affine function. -/
def extend (r : ℚ) (a : α → ℚ) (s : Finset α) : Finset (Option α) :=
  if affVal r a s = 1 then insert none (s.map someEmb) else s.map someEmb

@[simp] theorem some_mem_extend (r : ℚ) (a : α → ℚ) (s : Finset α) (i : α) :
    some i ∈ extend r a s ↔ i ∈ s := by
  by_cases h : affVal r a s = 1 <;>
    simp [extend, h, someEmb, Finset.mem_map] <;>
    change (∃ a ∈ s, some a = some i) ↔ i ∈ s <;>
    simp

@[simp] theorem none_mem_extend (r : ℚ) (a : α → ℚ) (s : Finset α) :
    none ∈ extend r a s ↔ affVal r a s = 1 := by
  by_cases h : affVal r a s = 1 <;>
    simp [extend, h, someEmb, Finset.mem_map]

theorem extend_injective (r : ℚ) (a : α → ℚ) :
    Function.Injective (extend r a) := by
  intro s t h
  ext i
  have h' := congrArg (fun u : Finset (Option α) => some i ∈ u) h
  simpa using iff_of_eq h'

theorem extend_bit_none {r : ℚ} {a : α → ℚ} {s : Finset α}
    (hf : affVal r a s = 0 ∨ affVal r a s = 1) :
    bit (extend r a s) none = affVal r a s := by
  simpa [bit] using binary_eq_bit hf

variable [Fintype α]

def negSet (r : ℚ) (a : α → ℚ) : Finset (Option α) :=
  Finset.univ.filter (fun i => signed r a i < 0)

@[simp] theorem mem_negSet (r : ℚ) (a : α → ℚ) (i : Option α) :
    i ∈ negSet r a ↔ signed r a i < 0 := by simp [negSet]

def normTarget (r : ℚ) (a : α → ℚ) : ℚ :=
  |r| + ∑ i ∈ negSet r a, wNorm r a i

def normExtend (r : ℚ) (a : α → ℚ) (s : Finset α) : Finset (Option α) :=
  flip (negSet r a) (extend r a s)

theorem normExtend_injective (r : ℚ) (a : α → ℚ) :
    Function.Injective (normExtend r a) :=
  (flip_injective (negSet r a)).comp (extend_injective r a)

def normGraph (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ) :
    Finset (Finset (Option α)) :=
  E.image (normExtend r a)

@[simp] theorem normGraph_card (E : Finset (Finset α)) (r : ℚ) (a : α → ℚ) :
    (normGraph E r a).card = E.card :=
  Finset.card_image_of_injOn (normExtend_injective r a).injOn

theorem normTarget_ge (r : ℚ) (a : α → ℚ) : |r| ≤ normTarget r a := by
  unfold normTarget
  have h : 0 ≤ ∑ i ∈ negSet r a, wNorm r a i := by
    apply Finset.sum_nonneg
    intro i hi
    exact abs_nonneg _
  linarith

theorem sum_option_eqCoef {r : ℚ} {a : α → ℚ} {s : Finset α}
    (hf : affVal r a s = 0 ∨ affVal r a s = 1) :
    ∑ i : Option α, eqCoef a i * bit (extend r a s) i = r := by
  classical
  rw [univ_option, Finset.sum_insertNone]
  change 1 * bit (extend r a s) none + ∑ i : α, -a i * bit (extend r a s) (some i) = r
  rw [extend_bit_none hf]
  have h : (∑ i : α, -a i * bit (extend r a s) (some i)) = -(∑ i ∈ s, a i) := by
    rw [← Finset.sum_neg_distrib, ← sum_bit_eq s (fun i => -a i)]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hs : i ∈ s <;> simp [bit, hs]
  rw [h]
  simp [affVal]

theorem signed_sum_extend {r : ℚ} {a : α → ℚ} {s : Finset α}
    (hf : affVal r a s = 0 ∨ affVal r a s = 1) :
    ∑ i : Option α, signed r a i * bit (extend r a s) i = |r| := by
  calc
    _ = orient r * ∑ i : Option α, eqCoef a i * bit (extend r a s) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [signed, mul_assoc]
    _ = |r| := by rw [sum_option_eqCoef hf, orient_mul_self]

theorem normGraph_weight {E : Finset (Finset α)} {r : ℚ} {a : α → ℚ}
    (hf : AffineBinary E r a) {t : Finset (Option α)}
    (ht : t ∈ normGraph E r a) :
    ∑ i ∈ t, wNorm r a i = normTarget r a := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  rw [← sum_bit_eq (normExtend r a s) (wNorm r a)]
  unfold normTarget
  have h := signed_sum_extend (hf s hs)
  calc
    ∑ i : Option α, wNorm r a i * bit (normExtend r a s) i =
        ∑ i : Option α, (signed r a i * bit (extend r a s) i +
          if i ∈ negSet r a then wNorm r a i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [normExtend, bit_flip]
      by_cases hn : signed r a i < 0
      · have hneg : i ∈ negSet r a := (mem_negSet r a i).mpr hn
        simp [hneg, wNorm, abs_of_neg hn] <;> ring
      · have hneg : i ∉ negSet r a := by simpa using hn
        simp [hneg, wNorm, abs_of_nonneg (le_of_not_gt hn)]
    _ = |r| + ∑ i ∈ negSet r a, wNorm r a i := by
      rw [Finset.sum_add_distrib, h]
      congr 1
      have he : (Finset.univ.filter fun i : Option α => i ∈ negSet r a) = negSet r a := by
        ext i; simp
      calc
        _ = ∑ i ∈ Finset.univ.filter (fun i : Option α => i ∈ negSet r a), wNorm r a i := by
          rw [Finset.sum_filter]
        _ = _ := by rw [he]

/-- Coefficients of another affine function after the same bit flips. -/
def liftCoef (r : ℚ) (a b : α → ℚ) (i : Option α) : ℚ :=
  if i ∈ negSet r a then -base b i else base b i

def liftConst (r u : ℚ) (a b : α → ℚ) : ℚ :=
  u + ∑ i ∈ negSet r a, base b i

theorem lift_eval (r u : ℚ) (a b : α → ℚ) (s : Finset α) :
    affVal (liftConst r u a b) (liftCoef r a b) (normExtend r a s) =
      affVal u b s := by
  classical
  have hb : ∑ i : Option α, base b i * bit (extend r a s) i = ∑ i ∈ s, b i := by
    rw [univ_option, Finset.sum_insertNone]
    simp only [base, zero_mul, zero_add]
    rw [← sum_bit_eq s b]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hs : i ∈ s <;> simp [bit, hs]
  have hsum :
      ∑ i : Option α, (liftCoef r a b i) * bit (normExtend r a s) i =
      ∑ i : Option α, (base b i * bit (extend r a s) i -
        if i ∈ negSet r a then base b i else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [normExtend, bit_flip]
    by_cases hn : i ∈ negSet r a
    · simp [liftCoef, hn] <;> ring
    · simp [liftCoef, hn]
  unfold affVal liftConst
  rw [← sum_bit_eq (normExtend r a s), hsum, Finset.sum_sub_distrib, hb]
  have he : (∑ i : Option α, if i ∈ negSet r a then base b i else 0) =
      ∑ i ∈ negSet r a, base b i := by
    have he' : (Finset.univ.filter fun i : Option α => i ∈ negSet r a) = negSet r a := by
      ext i; simp
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i : Option α => i ∈ negSet r a), base b i := by
        rw [Finset.sum_filter]
      _ = _ := by rw [he']
  rw [he]
  ring

#print axioms normGraph_card
#print axioms normGraph_weight
#print axioms lift_eval

end Rigidity
end ACZ
