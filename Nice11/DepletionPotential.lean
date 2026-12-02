import Nice11.PathRegularity

/-! Stage 6A: logarithmic depletion potential and finite-cell accounting. -/

open scoped BigOperators
namespace Nice11
noncomputable section
set_option maxHeartbeats 2000000

/-- Primitive of log on the positive reals. -/
def depletionPrimitive (x : ℝ) : ℝ := x * Real.log x - x

/-- The integral of log(t+δ) from q to 1, written without integration. -/
def depletionPotential (δ q : ℝ) : ℝ :=
  depletionPrimitive (1 + δ) - depletionPrimitive (q + δ)

/-- Supporting-line inequality for x log x - x, obtained from log t ≤ t-1. -/
theorem depletionPrimitive_tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    depletionPrimitive x + (y - x) * Real.log x ≤ depletionPrimitive y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at h
  have hmul := mul_le_mul_of_nonneg_right h hy.le
  have hdiv : (x / y - 1) * y = x - y := by
    field_simp [ne_of_gt hy] <;> ring
  rw [hdiv] at hmul
  unfold depletionPrimitive
  nlinarith only [hmul]

/-- The depletion potential lies below every tangent line. -/
theorem depletionPotential_tangent (δ q Q : ℝ) (hδ : 0 < δ)
    (hq : 0 ≤ q) (hQ : 0 ≤ Q) :
    depletionPotential δ q ≤ depletionPotential δ Q - (q - Q) * Real.log (Q + δ) := by
  have h := depletionPrimitive_tangent (Q + δ) (q + δ) (by linarith) (by linarith)
  unfold depletionPotential
  nlinarith only [h]

/-- Weighted Jensen inequality, using the supporting line at the specified mean. -/
theorem depletionPotential_weighted {I : Type*} (A : Finset I) (m q : I → ℝ)
    (δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hm : ∀ i ∈ A, 0 ≤ m i) (hq : ∀ i ∈ A, 0 ≤ q i)
    (hmean : (∑ i ∈ A, m i * q i) = (∑ i ∈ A, m i) * Q) :
    (∑ i ∈ A, m i * depletionPotential δ (q i)) ≤
      (∑ i ∈ A, m i) * depletionPotential δ Q := by
  calc
    _ ≤ ∑ i ∈ A, m i * (depletionPotential δ Q - (q i - Q) * Real.log (Q + δ)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (depletionPotential_tangent δ (q i) Q hδ (hq i hi) hQ) (hm i hi)
    _ = ∑ i ∈ A, (m i * depletionPotential δ Q - (m i * q i - m i * Q) * Real.log (Q + δ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      have hz : (∑ i ∈ A, (m i * q i - m i * Q)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, sub_self]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hz,
        zero_mul, sub_zero]

/-- A cell of mass m and remaining count n, with a telescoping correction
    that allows up to two simultaneous removals per step. -/
def depletionCellScore (δ m n : ℝ) : ℝ :=
  m * depletionPotential δ (n / m) +
    2 * (Real.log (1 + δ) - Real.log (n / m + δ))

theorem depletionCellScore_full (δ m : ℝ) (hm : 0 < m) :
    depletionCellScore δ m m = 0 := by
  simp [depletionCellScore, depletionPotential, div_self (ne_of_gt hm)]

/-- Charging every removed item at the OLD density is safe, even for a pair
    removed from the same cell. The log correction telescopes. -/
theorem depletionCellScore_step (δ m n n' : ℝ) (hδ : 0 < δ) (hm : 0 < m)
    (hn' : 0 ≤ n') (hmono : n' ≤ n) (hd : n - n' ≤ 2) :
    (n - n') * Real.log (n / m + δ) ≤
      depletionCellScore δ m n' - depletionCellScore δ m n := by
  let x := n' / m + δ
  let y := n / m + δ
  have hx : 0 < x := by dsimp [x]; positivity
  have hn : 0 ≤ n := hn'.trans hmono
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : x ≤ y := add_le_add (div_le_div_of_nonneg_right hmono hm.le) (le_refl δ)
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have hdiff : m * (y - x) = n - n' := by
    dsimp [x, y]
    field_simp [ne_of_gt hm] <;> ring
  have ht := depletionPrimitive_tangent x y hx hy
  have ht' : (y - x) * Real.log x ≤ depletionPrimitive y - depletionPrimitive x := by
    linarith only [ht]
  have haux : (n - n') * Real.log x ≤ m * (depletionPrimitive y - depletionPrimitive x) := by
    calc
      _ = m * ((y - x) * Real.log x) := by rw [← hdiff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' hm.le
  have hgap := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hlog)
  unfold depletionCellScore depletionPotential
  change (n - n') * Real.log y ≤
    m * (depletionPrimitive (1 + δ) - depletionPrimitive x) +
        2 * (Real.log (1 + δ) - Real.log x) -
      (m * (depletionPrimitive (1 + δ) - depletionPrimitive y) +
        2 * (Real.log (1 + δ) - Real.log y))
  nlinarith only [haux, hgap]

/-- Bound the total correction per cell independently of its size. -/
theorem depletionCellScore_bound (δ m n : ℝ) (hδ : 0 < δ) (hm : 0 < m)
    (hn : 0 ≤ n) :
    depletionCellScore δ m n ≤ m * depletionPotential δ (n / m) +
      2 * (Real.log (1 + δ) - Real.log δ) := by
  have h : δ ≤ n / m + δ := by linarith [div_nonneg hn hm.le]
  have hl := Real.log_le_log hδ h
  unfold depletionCellScore
  linarith only [hl]

/-- Sum the potential increments over a finite sequence of cell counts. -/
theorem depletionCell_path (δ m : ℝ) (n : ℕ → ℝ) (hδ : 0 < δ) (hm : 0 < m)
    (hstart : n 0 = m) (k : ℕ)
    (hpos : ∀ j ≤ k, 0 ≤ n j)
    (hstep : ∀ j < k, n (j + 1) ≤ n j ∧ n j - n (j + 1) ≤ 2) :
    (∑ j ∈ Finset.range k, (n j - n (j + 1)) * Real.log (n j / m + δ)) ≤
      depletionCellScore δ m (n k) := by
  induction k with
  | zero => simp [hstart, depletionCellScore_full δ m hm]
  | succ k ih =>
    have hprev := ih (fun j hj => hpos j (by omega)) (fun j hj => hstep j (by omega))
    have hs := hstep k (by omega)
    have hlast := depletionCellScore_step δ m (n k) (n (k + 1)) hδ hm
      (hpos (k + 1) (by omega)) hs.1 hs.2
    rw [Finset.sum_range_succ]
    linarith only [hprev, hlast]

/-- A partition with total remaining density Q has a uniform terminal score
    bound. No equal-size-cell hypothesis is needed. -/
theorem depletionScore_sum_bound {I : Type*} (A : Finset I) (m n : I → ℝ)
    (δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hm : ∀ i ∈ A, 0 < m i) (hn : ∀ i ∈ A, 0 ≤ n i)
    (hmean : (∑ i ∈ A, n i) = (∑ i ∈ A, m i) * Q) :
    (∑ i ∈ A, depletionCellScore δ (m i) (n i)) ≤
      (∑ i ∈ A, m i) * depletionPotential δ Q +
        (A.card : ℝ) * (2 * (Real.log (1 + δ) - Real.log δ)) := by
  have he : (∑ i ∈ A, m i * (n i / m i)) = ∑ i ∈ A, n i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ne_of_gt (hm i hi)]
  have hj := depletionPotential_weighted A m (fun i => n i / m i) δ Q hδ hQ
    (fun i hi => (hm i hi).le) (fun i hi => div_nonneg (hn i hi) (hm i hi).le)
    (he.trans hmean)
  calc
    _ ≤ ∑ i ∈ A, (m i * depletionPotential δ (n i / m i) +
      2 * (Real.log (1 + δ) - Real.log δ)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact depletionCellScore_bound δ (m i) (n i) hδ (hm i hi) (hn i hi)
    _ = (∑ i ∈ A, m i * depletionPotential δ (n i / m i)) +
        (A.card : ℝ) * (2 * (Real.log (1 + δ) - Real.log δ)) := by
      rw [Finset.sum_add_distrib]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add hj le_rfl

/-- Aggregate path bound: each step charges the removed labels at their
    pre-step cell density, starting with every cell full. -/
theorem depletion_partition_path {I : Type*} (A : Finset I) (m : I → ℝ)
    (n : ℕ → I → ℝ) (δ Q : ℝ) (k : ℕ) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hm : ∀ i ∈ A, 0 < m i) (hstart : ∀ i ∈ A, n 0 i = m i)
    (hpos : ∀ i ∈ A, ∀ j ≤ k, 0 ≤ n j i)
    (hstep : ∀ i ∈ A, ∀ j < k, n (j + 1) i ≤ n j i ∧ n j i - n (j + 1) i ≤ 2)
    (hmean : (∑ i ∈ A, n k i) = (∑ i ∈ A, m i) * Q) :
    (∑ j ∈ Finset.range k, ∑ i ∈ A,
      (n j i - n (j + 1) i) * Real.log (n j i / m i + δ)) ≤
      (∑ i ∈ A, m i) * depletionPotential δ Q +
        (A.card : ℝ) * (2 * (Real.log (1 + δ) - Real.log δ)) := by
  rw [Finset.sum_comm]
  apply le_trans _ (depletionScore_sum_bound A m (n k) δ Q hδ hQ hm
    (fun i hi => hpos i hi k le_rfl) hmean)
  apply Finset.sum_le_sum
  intro i hi
  exact depletionCell_path δ (m i) (fun j => n j i) hδ (hm i hi) (hstart i hi) k
    (hpos i hi) (hstep i hi)

end
end Nice11
