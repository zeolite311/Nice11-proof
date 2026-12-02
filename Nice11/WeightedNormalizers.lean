import Nice11.ExceptionalOffsets

/-! Stage 8A: stability of residual correlations and affine weighted normalizers. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 3000000

variable {p : ℕ} [NeZero p] {Y : Type*}

/-- The affine map used by the two output digits is a permutation. -/
def affineLabelEquiv (hp : Nat.Prime p) (hp8 : 8 < p) (c : ZMod p) : ZMod p ≃ ZMod p := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(3 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by simpa using h
    have hm := nat_mod_eq_of_zmod_eq p 3 0 h'
    rw [Nat.mod_eq_of_lt (show 3 < p by omega), Nat.zero_mod] at hm
    omega
  exact {
    toFun := fun x => 3 * x + c
    invFun := fun y => (3 : ZMod p)⁻¹ * (y - c)
    left_inv := fun x => by
      simp only [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ h3, one_mul]
    right_inv := fun y => by
      simp only [← mul_assoc, mul_inv_cancel₀ h3, one_mul, sub_add_cancel] }

theorem affineLabel_sum (hp : Nat.Prime p) (hp8 : 8 < p) (c : ZMod p)
    (f : ZMod p → ℝ) :
    (∑ x, f (3 * x + c)) = ∑ x, f x := by
  exact Fintype.sum_equiv (affineLabelEquiv hp hp8 c) (fun x => f (3 * x + c)) f (fun _ => rfl)

/-- The difference of two autocorrelations is bounded by twice the L1 change
    times a uniform bound on the two residuals. -/
theorem affine_autocorrelation_l1 (hp : Nat.Prime p) (hp8 : 8 < p)
    (f g : ZMod p → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M) (hg : ∀ x, ‖g x‖ ≤ M) (c : ZMod p) :
    ‖affineCorrelation 3 f f c - affineCorrelation 3 g g c‖ ≤
      (2 * M * ∑ x, ‖f x - g x‖) / (p : ℝ) := by
  rw [affineCorrelation, affineCorrelation, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  calc
    _ ≤ ∑ x, ‖f x * f (3 * x + c) - g x * g (3 * x + c)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (M * ‖f x - g x‖ + M * ‖f (3 * x + c) - g (3 * x + c)‖) := by
      apply Finset.sum_le_sum
      intro x _
      have he : f x * f (3 * x + c) - g x * g (3 * x + c) =
          (f x - g x) * f (3 * x + c) + g x * (f (3 * x + c) - g (3 * x + c)) := by ring
      rw [he]
      calc
        _ ≤ ‖(f x - g x) * f (3 * x + c)‖ + ‖g x * (f (3 * x + c) - g (3 * x + c))‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul, norm_mul, mul_comm ‖f x - g x‖]
          exact add_le_add (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        affineLabel_sum hp hp8 c (fun x => ‖f x - g x‖)]
      ring

/-- Uniform adjacent-depth bound on the same valid integer's residual correlations. -/
theorem offsetCorrelation_adjacent (π : ZMod p → Y) (r j : ℕ) (δ : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (hv : valid p r (j + 1))
    (c : ZMod p) :
    ‖offsetCorrelation π r (j + 1) δ c - offsetCorrelation π r j δ c‖ ≤
      (4 * (2 / δ + 1 / δ ^ 2) / δ) / (p : ℝ) := by
  have h := affine_autocorrelation_l1 hp hp8 (offsetResidual π r (j + 1) δ)
    (offsetResidual π r j δ) (1 / δ) (by positivity)
    (offsetResidual_norm π r (j + 1) δ hδ) (offsetResidual_norm π r j δ hδ) c
  change ‖offsetCorrelation π r (j + 1) δ c - offsetCorrelation π r j δ c‖ ≤ _ at h
  refine h.trans ?_
  have hl := partitionResidual_l1 π (availableDigit p r (j + 1)) (availableDigit p r j) δ hδ
    (availableDigit_bounds p r (j + 1)) (availableDigit_bounds p r j)
  have hu := availableDigit_l1 (p := p) r j (j + 1) (by omega) hv
  have hu' : (∑ x : ZMod p, |availableDigit p r (j + 1) x - availableDigit p r j x|) = 2 := by
    calc
      _ = ∑ x : ZMod p, |availableDigit p r j x - availableDigit p r (j + 1) x| := by
        apply Finset.sum_congr rfl
        intro x _
        exact abs_sub_comm _ _
      _ = _ := by rw [hu, Nat.cast_add, Nat.cast_one]; ring
  rw [hu'] at hl
  have hl' : (∑ x, ‖offsetResidual π r (j + 1) δ x - offsetResidual π r j δ x‖) ≤
      (2 / δ + 1 / δ ^ 2) * 2 := by
    simpa only [offsetResidual, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  calc
    _ ≤ 2 * (1 / δ) * ((2 / δ + 1 / δ ^ 2) * 2) :=
      mul_le_mul_of_nonneg_left hl' (by positivity)
    _ = _ := by ring

/-- Passing to a prefix does not change its residual. -/
theorem offsetResidual_mod_prefix (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) :
    offsetResidual π (r % p ^ j) j δ = offsetResidual π r j δ := by
  have h := availableDigit_mod_prefix p r j (Nat.pos_of_ne_zero (NeZero.ne p))
  funext x
  simp only [offsetResidual, h]

theorem offsetCorrelation_mod_prefix (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (c : ZMod p) :
    offsetCorrelation π (r % p ^ j) j δ c = offsetCorrelation π r j δ c := by
  simp only [offsetCorrelation, offsetResidual_mod_prefix]

/-- The normalizer includes the collision exclusion explicitly. -/
def weightedLabelTerm (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (c x : ZMod p) : ℝ :=
  if x = 3 * x + c then 0 else
    partitionWeight π (availableDigit p r j) δ x *
      partitionWeight π (availableDigit p r j) δ (3 * x + c)

def weightedNormalizer (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (c : ZMod p) : ℝ :=
  (∑ x, weightedLabelTerm π r j δ c x) / (p : ℝ)

theorem weightedLabelTerm_bounds (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (c x : ZMod p) : 0 ≤ weightedLabelTerm π r j δ c x ∧
      weightedLabelTerm π r j δ c x ≤ (1 / δ) ^ 2 := by
  have hx := partitionWeight_bounds π (availableDigit p r j) δ hδ (availableDigit_bounds p r j) x
  have hy := partitionWeight_bounds π (availableDigit p r j) δ hδ (availableDigit_bounds p r j) (3*x+c)
  unfold weightedLabelTerm
  split
  · exact ⟨le_rfl, sq_nonneg _⟩
  · exact ⟨mul_nonneg hx.1 hy.1, by
      rw [pow_two]
      exact mul_le_mul hx.2.1 hy.2.1 hy.1 (by positivity)⟩

theorem weightedNormalizer_bounds (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (c : ZMod p) : 0 ≤ weightedNormalizer π r j δ c ∧
      weightedNormalizer π r j δ c ≤ 1 / δ ^ 2 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold weightedNormalizer
  refine ⟨div_nonneg (Finset.sum_nonneg (fun x _ => (weightedLabelTerm_bounds π r j δ hδ c x).1)) hp.le, ?_⟩
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ ∑ _x : ZMod p, (1 / δ) ^ 2 := Finset.sum_le_sum (fun x _ => (weightedLabelTerm_bounds π r j δ hδ c x).2)
    _ = _ := by simp [div_pow, nsmul_eq_mul, mul_comm]

/-- Expansion of the product of the shifted real residuals, including the
    normalization and exact cancellation of both linear terms. -/
theorem shifted_residual_mean (hp : Nat.Prime p) (hp8 : 8 < p)
    (v : ZMod p → ℝ) (hv : ∑ x, v x = 0) (c : ZMod p) :
    (∑ x, (1 + v x) * (1 + v (3*x+c))) / (p : ℝ) =
      1 + (∑ x, v x * v (3*x+c)) / (p : ℝ) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (∑ x, (1 + v x) * (1 + v (3*x+c))) =
      ∑ x, ((1 : ℝ) + v x + v (3*x+c) + v x * v (3*x+c)) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    affineLabel_sum hp hp8 c v, hv, add_zero]
  field_simp <;> ring

/-- The weighted normalizer is bounded above by one plus the correlation norm. -/
theorem weightedNormalizer_correlation (π : ZMod p → Y) (r j : ℕ) (δ : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (c : ZMod p) :
    weightedNormalizer π r j δ c ≤ 1 + ‖offsetCorrelation π r j δ c‖ := by
  let v := partitionResidual π (availableDigit p r j) δ
  have hv : ∑ x, v x = 0 := partitionResidual_sum_zero π (availableDigit p r j) δ
  have hcorr : offsetCorrelation π r j δ c =
      (((∑ x, v x * v (3*x+c)) / (p : ℝ) : ℝ) : ℂ) := by
    simp only [offsetCorrelation, affineCorrelation, offsetResidual, v, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  unfold weightedNormalizer
  calc
    _ ≤ (∑ x, (1 + v x) * (1 + v (3*x+c))) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      apply Finset.sum_le_sum
      intro x _
      have hx := partitionWeight_bounds π (availableDigit p r j) δ hδ (availableDigit_bounds p r j) x
      have hy := partitionWeight_bounds π (availableDigit p r j) δ hδ (availableDigit_bounds p r j) (3*x+c)
      have hx' : 0 ≤ 1 + v x := hx.1.trans hx.2.2
      have hy' : 0 ≤ 1 + v (3*x+c) := hy.1.trans hy.2.2
      unfold weightedLabelTerm
      split
      · exact mul_nonneg hx' hy'
      · exact mul_le_mul hx.2.2 hy.2.2 hy.1 hx'
    _ = 1 + (∑ x, v x * v (3*x+c)) / (p : ℝ) := shifted_residual_mean hp hp8 v hv c
    _ ≤ _ := by
      rw [hcorr, Complex.norm_real, Real.norm_eq_abs]
      have ha := le_abs_self ((∑ x, v x * v (3*x+c)) / (p : ℝ))
      linarith only [ha]

/-- A valid adjacent step with small old correlation has a small new normalizer. -/
theorem weightedNormalizer_adjacent (π : ZMod p → Y) (r j : ℕ) (δ η : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (hv : valid p r (j+1))
    (c : ZMod p) (hsmall : ‖offsetCorrelation π r j δ c‖ ≤ η) :
    weightedNormalizer π r (j+1) δ c ≤
      1 + η + (4 * (2 / δ + 1 / δ ^ 2) / δ) / (p : ℝ) := by
  have h := offsetCorrelation_adjacent π r j δ hp hp8 hδ hv c
  have ht := norm_add_le (offsetCorrelation π r (j+1) δ c - offsetCorrelation π r j δ c)
    (offsetCorrelation π r j δ c)
  rw [sub_add_cancel] at ht
  linarith [weightedNormalizer_correlation π r (j+1) δ hp hp8 hδ c]

end
end Nice11
