import Mathlib

open scoped BigOperators

namespace Nice11

noncomputable section

/-- Finite Markov inequality for arbitrary nonnegative mass and wealth. -/
theorem weighted_event_bound {Ω : Type*} [Fintype Ω]
    (mass wealth : Ω → ℝ) (event : Ω → Prop) [DecidablePred event]
    (a : ℝ) (hm : ∀ x, 0 ≤ mass x) (hw : ∀ x, 0 ≤ wealth x)
    (he : ∀ x, event x → a ≤ wealth x) :
    a * (∑ x, if event x then mass x else 0) ≤ ∑ x, mass x * wealth x := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : event x
  · simp only [if_pos h]
    simpa only [mul_comm a (mass x)] using
      (mul_le_mul_of_nonneg_left (he x h) (hm x))
  · simp only [if_neg h, mul_zero]
    exact mul_nonneg (hm x) (hw x)

/-- Normalization of one weighted transition. -/
theorem row_normalization {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hZ : (∑ x, w x) ≠ 0) :
    (∑ x, w x / (∑ y, w y)) = 1 := by
  classical
  rw [← Finset.sum_div, div_self hZ]

/-- Weighted mass after a transition. -/
def propagate {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ)
    (K : Ω → Ω → ℝ) (y : Ω) : ℝ := ∑ x, mass x * K x y

/-- A finite substitute for the nonnegative supermartingale step. -/
theorem propagate_total_le {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ)
    (K : Ω → Ω → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (hK : ∀ x, (∑ y, K x y) ≤ 1) :
    (∑ y, propagate mass K y) ≤ ∑ x, mass x := by
  classical
  unfold propagate
  rw [Finset.sum_comm]
  calc
    (∑ x, ∑ y, mass x * K x y) = ∑ x, mass x * (∑ y, K x y) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ x, mass x := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hK x) (hm x)

/-- Pythagorean identity for nested conditional averages, once orthogonality is shown. -/
theorem projection_energy {Ω : Type*} [Fintype Ω] (q q' : Ω → ℝ)
    (horth : (∑ x, q x * (q' x - q x)) = 0) :
    (∑ x, q' x ^ 2) = (∑ x, q x ^ 2) + ∑ x, (q' x - q x) ^ 2 := by
  classical
  calc
    (∑ x, q' x ^ 2) = ∑ x, (q x ^ 2 + 2 * (q x * (q' x - q x)) +
        (q' x - q x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (∑ x, q x ^ 2) + ∑ x, (q' x - q x) ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

end
end Nice11
