import Mathlib

/-!
Frozen target for Conjecture 11 (published 30 November 2026).
Source: https://raw.githubusercontent.com/danstoyell/nice_numbers_research/main/conjectures/conjectures.tex
This file contains definitions, not a proof of the conjecture.
-/

open scoped BigOperators

namespace Nice11

/-- Position j, counted from the units digit. Positions beyond the length are zero. -/
def digit (p n j : ℕ) : ℕ := (n / p ^ j) % p

/-- Index 0 selects the square, index 1 the cube; each has exactly k positions. -/
def outputDigit (p r k : ℕ) (i : Fin 2 × Fin k) : ℕ :=
  digit p (if i.1.val = 0 then r ^ 2 else r ^ 3) i.2.val

/-- All 2k positions have different labels, including across the two powers. -/
def valid (p r k : ℕ) : Prop := Function.Injective (outputDigit p r k)

/-- The sample space is literally the least nonnegative residues modulo p^k ending in 2. -/
def admissibleRoots (p k : ℕ) : Finset ℕ :=
  (Finset.range (p ^ k)).filter (fun r => r % p = 2)

/-- The successful roots in the same sample space. -/
noncomputable def goodRoots (p k : ℕ) : Finset ℕ := by
  classical
  exact (admissibleRoots p k).filter (fun r => valid p r k)

/-- Uniform conditional probability on the stated sample space. -/
noncomputable def probability (p k : ℕ) : ℝ :=
  ((goodRoots p k).card : ℝ) / ((admissibleRoots p k).card : ℝ)

/-- (p-2) falling factorial (2k-2), divided by p^(2k-2). -/
noncomputable def randomPrediction (p k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (2 * k - 2), ((p : ℝ) - 2 - (j : ℝ))) /
    (p : ℝ) ^ (2 * k - 2)

/-- The published conjecture, with the exp(o(p)) factor expressed as an
    eventual two-sided exponential sandwich. Positivity is explicit, so the
    assertion cannot exploit any convention for division by zero or log zero. -/
def Conjecture11 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
    Nat.Prime p → p % 20 = 13 →
    0 < probability p (p / 5) ∧
    0 < randomPrediction p (p / 5) ∧
    randomPrediction p (p / 5) * Real.exp (-ε * (p : ℝ)) ≤
      probability p (p / 5) ∧
    probability p (p / 5) ≤
      randomPrediction p (p / 5) * Real.exp (ε * (p : ℝ))

end Nice11
