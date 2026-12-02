import Nice11.PartitionAverages

/-! Stage 5B: stability of partition residuals and their Fourier coefficients. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 1000000

variable {X Y : Type*} [Fintype X]

/-- Conditional averaging is an L1 contraction. -/
theorem cellAverage_l1_contract (π : X → Y) (u v : X → ℝ) :
    (∑ x, |cellAverage π u x - cellAverage π v x|) ≤ ∑ x, |u x - v x| := by
  let d : X → ℝ := fun x => cellAverage π u x - cellAverage π v x
  let g : X → ℝ := fun x => if 0 ≤ d x then 1 else -1
  have hg : CellConstant π g := by
    intro x y h
    have hd : d x = d y := by
      dsimp [d]
      rw [cellAverage_constant π u x y h, cellAverage_constant π v x y h]
    simp only [g, hd]
  have h1 := cellAverage_pairing π u g hg
  have h2 := cellAverage_pairing π v g hg
  calc
    _ = ∑ x, d x * g x := by
      apply Finset.sum_congr rfl
      intro x _
      change |d x| = d x * g x
      by_cases hx : 0 ≤ d x
      · simp [g, hx, abs_of_nonneg hx]
      · simp [g, hx, abs_of_neg (lt_of_not_ge hx)]
    _ = ∑ x, (u x - v x) * g x := by
      simp only [d, sub_mul, Finset.sum_sub_distrib, h1, h2]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : 0 ≤ d x
      · simpa [g, hx] using le_abs_self (u x - v x)
      · simpa [g, hx] using neg_le_abs (u x - v x)

/-- Elementary bound for the difference of two regularized ratios. -/
theorem residual_ratio_difference (a b q r δ : ℝ) (hδ : 0 < δ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hb : |b - r| ≤ 1) :
    |(a - q) / (q + δ) - (b - r) / (r + δ)| ≤
      (|a - b| + |q - r|) / δ + |q - r| / δ ^ 2 := by
  have hqd : 0 < q + δ := by linarith
  have hrd : 0 < r + δ := by linarith
  have he : (a - q) / (q + δ) - (b - r) / (r + δ) =
      ((a - b) - (q - r)) / (q + δ) +
        ((b - r) * (r - q)) / ((q + δ) * (r + δ)) := by
    field_simp [hqd.ne', hrd.ne']
    <;> ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hqd]
    calc
      _ ≤ (|a - b| + |q - r|) / (q + δ) := by
        apply div_le_div_of_nonneg_right _ hqd.le
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (a - b) (-(q - r)))
      _ ≤ _ := div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hδ (by linarith)
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos hqd hrd), abs_sub_comm r q]
    calc
      _ ≤ |q - r| / ((q + δ) * (r + δ)) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg hqd.le hrd.le)
        simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg (q - r))
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0 < δ ^ 2)
        nlinarith [mul_nonneg hq hr, mul_nonneg hq hδ.le, mul_nonneg hr hδ.le]

/-- L1 stability with a constant independent of alphabet size and partition. -/
theorem partitionResidual_l1 (π : X → Y) (u v : X → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    (∑ x, |partitionResidual π u δ x - partitionResidual π v δ x|) ≤
      (2 / δ + 1 / δ ^ 2) * ∑ x, |u x - v x| := by
  have hc := cellAverage_l1_contract π u v
  calc
    _ ≤ ∑ x, ((|u x - v x| + |cellAverage π u x - cellAverage π v x|) / δ +
          |cellAverage π u x - cellAverage π v x| / δ ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      have hq := cellAverage_bounds π u hu x
      have hr := cellAverage_bounds π v hv x
      have hb : |v x - cellAverage π v x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hv x).1, (hv x).2, hr.1, hr.2]
      exact residual_ratio_difference _ _ _ _ _ hδ hq.1 hr.1 hb
    _ = ((∑ x, |u x - v x|) + ∑ x, |cellAverage π u x - cellAverage π v x|) / δ +
          (∑ x, |cellAverage π u x - cellAverage π v x|) / δ ^ 2 := by
      simp only [Finset.sum_add_distrib, add_div, Finset.sum_div]
    _ ≤ ((∑ x, |u x - v x|) + ∑ x, |u x - v x|) / δ +
          (∑ x, |u x - v x|) / δ ^ 2 := by
      exact add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl hc) hδ.le)
        (div_le_div_of_nonneg_right hc (sq_nonneg δ))
    _ = _ := by ring

variable {p : ℕ} [NeZero p]

/-- Fourier coefficient differences are bounded by normalized L1 distance. -/
theorem fourierCoeff_l1_difference (f g : ZMod p → ℂ) (a : ZMod p) :
    ‖fourierCoeff f a - fourierCoeff g a‖ ≤ (∑ x, ‖f x - g x‖) / (p : ℝ) := by
  rw [fourierCoeff_formula, fourierCoeff_formula, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  calc
    _ ≤ ∑ x, ‖ZMod.stdAddChar (-(x * a)) * (f x - g x)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, char_norm_one, one_mul]

/-- A fixed partition's residual coefficients vary slowly along a slowly changing path. -/
theorem partitionResidual_fourier_stability {Y : Type*} (π : ZMod p → Y)
    (u v : ZMod p → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (a : ZMod p) :
    ‖fourierCoeff (fun x => (partitionResidual π u δ x : ℂ)) a -
        fourierCoeff (fun x => (partitionResidual π v δ x : ℂ)) a‖ ≤
      (2 / δ + 1 / δ ^ 2) * (∑ x, |u x - v x|) / (p : ℝ) := by
  have h := fourierCoeff_l1_difference
    (fun x => (partitionResidual π u δ x : ℂ))
    (fun x => (partitionResidual π v δ x : ℂ)) a
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    partitionResidual_l1 π u v δ hδ hu hv

/-- Uniformly approximating a character changes its residual pairing by at most error/delta. -/
theorem residual_test_approx {Y : Type*} (π : ZMod p → Y) (u : ZMod p → ℝ)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (f g : ZMod p → ℂ)
    (hfg : ∀ x, ‖f x - g x‖ ≤ η) :
    ‖(∑ x, f x * (partitionResidual π u δ x : ℂ)) / (p : ℂ) -
      (∑ x, g x * (partitionResidual π u δ x : ℂ)) / (p : ℂ)‖ ≤ η / δ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp only [← sub_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (∑ x, ‖(f x - g x) * (partitionResidual π u δ x : ℂ)‖) / (p : ℝ) := by
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg p)
    _ ≤ (∑ _x : ZMod p, η * (1 / δ)) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hfg x) (partitionResidual_abs_le π u δ hδ hu x)
        (abs_nonneg _) hη
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
      <;> ring

end
end Nice11
