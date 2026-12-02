import Nice11.FiniteFourier

/-! Stage 4B: finite Fourier estimates for the lower bound. All transforms
use the normalized convention of Stage 4A. -/

open scoped BigOperators

namespace Nice11

noncomputable section

variable {p : ℕ} [NeZero p]

/-- The occupied-label indicator, as a complex-valued function. -/
def occupiedIndicator (S : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  if x ∈ S then 1 else 0

/-- The occupied fraction. -/
def occupiedDensity (S : Finset (ZMod p)) : ℝ := (S.card : ℝ) / (p : ℝ)

/-- Multiplication by a negative-sign Fourier character. -/
def modulateDigit (f : ZMod p → ℂ) (b : ZMod p) (x : ZMod p) : ℂ :=
  ZMod.stdAddChar (-(x * b)) * f x

/-- Subtract the occupied fraction from the indicator. -/
def centeredOccupied (S : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  occupiedIndicator S x - (occupiedDensity S : ℂ)

theorem occupiedIndicator_norm_le (S : Finset (ZMod p)) (x : ZMod p) :
    ‖occupiedIndicator S x‖ ≤ 1 := by
  by_cases h : x ∈ S <;> simp [occupiedIndicator, h]

theorem occupiedIndicator_sum (S : Finset (ZMod p)) :
    (∑ x, occupiedIndicator S x) = (S.card : ℂ) := by
  classical
  have hfilter : (Finset.univ.filter (fun x : ZMod p => x ∈ S)) = S := by
    ext x
    simp
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ∈ S), (1 : ℂ) := by
      rw [Finset.sum_filter] <;> rfl
    _ = _ := by rw [hfilter]; simp

theorem occupiedDensity_bounds (S : Finset (ZMod p)) :
    0 ≤ occupiedDensity S ∧ occupiedDensity S ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h : S.card ≤ p := by
    have h' := Finset.card_le_card (Finset.subset_univ S)
    simpa using h'
  constructor
  · exact div_nonneg (by positivity) hp.le
  · apply (div_le_iff₀ hp).2
    simpa using (show (S.card : ℝ) ≤ (p : ℝ) by exact_mod_cast h)

theorem occupiedCoeff_zero (S : Finset (ZMod p)) :
    fourierCoeff (occupiedIndicator S) 0 = (occupiedDensity S : ℂ) := by
  rw [fourierCoeff_zero, occupiedIndicator_sum]
  simp [occupiedDensity]

theorem centeredOccupied_norm_le (S : Finset (ZMod p)) (x : ZMod p) :
    ‖centeredOccupied S x‖ ≤ 1 := by
  have h := occupiedDensity_bounds S
  by_cases hx : x ∈ S
  · rw [centeredOccupied, occupiedIndicator, if_pos hx]
    have he : (1 : ℂ) - (occupiedDensity S : ℂ) =
        ((1 - occupiedDensity S : ℝ) : ℂ) := by push_cast <;> rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  · rw [centeredOccupied, occupiedIndicator, if_neg hx, zero_sub, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2

theorem centeredOccupied_coeff_zero (S : Finset (ZMod p)) :
    fourierCoeff (centeredOccupied S) 0 = 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [fourierCoeff_zero]
  have hc : (∑ _x : ZMod p, (occupiedDensity S : ℂ)) =
      (p : ℂ) * (occupiedDensity S : ℂ) := by
    simp [nsmul_eq_mul]
  change (∑ x : ZMod p, (occupiedIndicator S x - (occupiedDensity S : ℂ))) /
    (p : ℂ) = 0
  rw [Finset.sum_sub_distrib, occupiedIndicator_sum, hc]
  simp only [occupiedDensity]
  push_cast <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
/-- Multiplying by a character translates the Fourier frequency. -/
theorem modulateDigit_coeff (f : ZMod p → ℂ) (b a : ZMod p) :
    fourierCoeff (modulateDigit f b) a = fourierCoeff f (a + b) := by
  simp only [fourierCoeff_formula, modulateDigit]
  refine congrArg (fun z : ℂ => z / (p : ℂ)) ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  have h : -(x * a) + -(x * b) = -(x * (a + b)) := by ring
  rw [h]

theorem modulateDigit_norm (f : ZMod p → ℂ) (b x : ZMod p) :
    ‖modulateDigit f b x‖ = ‖f x‖ := by
  rw [modulateDigit, norm_mul, char_norm_one, one_mul]

/-- A bounded function has normalized Fourier energy at most one. -/
theorem fourier_energy_le_one (f : ZMod p → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ a, ‖fourierCoeff f a‖ ^ 2) ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [fourierCoeff_parseval]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      have h := hf x
      simpa only [pow_two, one_mul] using
        (mul_le_mul h h (norm_nonneg (f x)) (by norm_num : (0 : ℝ) ≤ 1))
    _ = _ := by simp

/-- Invertible affine frequency reindexing preserves total Fourier energy. -/
theorem FourierEnergy_reindex (s : ZMod p) (hs : s ≠ 0) (hp : Nat.Prime p)
    (f : ZMod p → ℂ) :
    (∑ a, ‖fourierCoeff f (-(s * a))‖ ^ 2) = ∑ a, ‖fourierCoeff f a‖ ^ 2 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let e : ZMod p ≃ ZMod p := {
    toFun := fun a => -(s * a)
    invFun := fun a => -(s⁻¹ * a)
    left_inv := fun a => by
      simp only [mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    right_inv := fun a => by
      simp only [mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hs, one_mul] }
  exact Fintype.sum_equiv e (fun a => ‖fourierCoeff f (-(s * a))‖ ^ 2)
    (fun a => ‖fourierCoeff f a‖ ^ 2) (fun _ => rfl)

/-- Modulated pair correlation: the zero mode is bounded separately.
The result is normalized by p in both the coefficient and the correlation. -/
theorem modulatedOccupied_energy_bound (S : Finset (ZMod p)) (s b : ZMod p)
    (ε : ℝ) (hp : Nat.Prime p) (hs : s ≠ 0) (hb : b ≠ 0) (hε : 0 ≤ ε)
    (hS : ∀ a : ZMod p, a ≠ 0 → ‖fourierCoeff (occupiedIndicator S) a‖ ≤ ε) :
    (∑ c, ‖affineCorrelation s (modulateDigit (occupiedIndicator S) b)
      (occupiedIndicator S) c‖ ^ 2) / (p : ℝ) ≤ 2 * ε ^ 2 := by
  classical
  let f := modulateDigit (occupiedIndicator S) b
  let g := occupiedIndicator S
  have hg0 : ‖fourierCoeff g 0‖ ≤ 1 := by
    rw [show g = occupiedIndicator S by rfl, occupiedCoeff_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (occupiedDensity_bounds S).1]
    exact (occupiedDensity_bounds S).2
  have hf0 : ‖fourierCoeff f 0‖ ≤ ε := by
    dsimp [f]
    rw [modulateDigit_coeff, zero_add]
    exact hS b hb
  have henergy : (∑ a, ‖fourierCoeff f (-(s * a))‖ ^ 2) ≤ 1 := by
    rw [FourierEnergy_reindex s hs hp f]
    apply fourier_energy_le_one
    intro x
    rw [show f = modulateDigit (occupiedIndicator S) b by rfl, modulateDigit_norm]
    exact occupiedIndicator_norm_le S x
  change (∑ c, ‖affineCorrelation s f g c‖ ^ 2) / (p : ℝ) ≤ 2 * ε ^ 2
  rw [affineCorrelation_energy]
  calc
    _ ≤ ∑ a : ZMod p, (ε ^ 2 * ‖fourierCoeff f (-(s * a))‖ ^ 2 +
        (if a = 0 then ε ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a = 0
      · subst a
        simp only [mul_zero, neg_zero, eq_self, if_true]
        have h1 : ‖fourierCoeff f 0‖ ^ 2 ≤ ε ^ 2 := by
          simpa only [pow_two] using
            mul_le_mul hf0 hf0 (norm_nonneg (fourierCoeff f 0)) hε
        have h2 : ‖fourierCoeff g 0‖ ^ 2 ≤ 1 := by
          simpa only [pow_two, one_mul] using
            (mul_le_mul hg0 hg0 (norm_nonneg (fourierCoeff g 0)) (by norm_num : (0 : ℝ) ≤ 1))
        calc
          _ ≤ ε ^ 2 * 1 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
          _ ≤ _ := by
            rw [mul_one]
            exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg ε)
              (sq_nonneg ‖fourierCoeff f 0‖))
      · simp only [if_neg ha, add_zero]
        have h1 := hS a ha
        have h2 : ‖fourierCoeff g a‖ ^ 2 ≤ ε ^ 2 := by
          change ‖fourierCoeff (occupiedIndicator S) a‖ ^ 2 ≤ ε ^ 2
          simpa only [pow_two] using
            mul_le_mul h1 h1 (norm_nonneg (fourierCoeff (occupiedIndicator S) a)) hε
        rw [mul_comm (ε ^ 2)]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = ε ^ 2 * (∑ a, ‖fourierCoeff f (-(s * a))‖ ^ 2) + ε ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ 2 * ε ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left henergy (sq_nonneg ε)]

/-- Subtracting the expected occupied overlap gives the centered correlation. -/
theorem centeredOccupied_correlation (S : Finset (ZMod p)) (s c : ZMod p) :
    affineCorrelation s (occupiedIndicator S) (centeredOccupied S) c =
      affineCorrelation s (occupiedIndicator S) (occupiedIndicator S) c -
        (occupiedDensity S : ℂ) ^ 2 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [affineCorrelation, centeredOccupied, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, occupiedIndicator_sum, sub_div]
  simp only [occupiedDensity]
  push_cast <;> field_simp <;> ring

/-- Centered overlap estimate for the greedy argument. -/
theorem occupiedOverlap_energy_bound (S : Finset (ZMod p)) (s : ZMod p) (ε : ℝ)
    (hp : Nat.Prime p) (hs : s ≠ 0) (hε : 0 ≤ ε)
    (hS : ∀ a : ZMod p, a ≠ 0 → ‖fourierCoeff (occupiedIndicator S) a‖ ≤ ε) :
    (∑ c, ‖affineCorrelation s (occupiedIndicator S) (occupiedIndicator S) c -
        (occupiedDensity S : ℂ) ^ 2‖ ^ 2) / (p : ℝ) ≤ ε ^ 2 := by
  have h := affineCorrelation_energy_bound s (occupiedIndicator S) (centeredOccupied S)
    ε hs hε hp (centeredOccupied_coeff_zero S) hS
  simp only [centeredOccupied_correlation] at h
  have he := fourier_energy_le_one (centeredOccupied S) (centeredOccupied_norm_le S)
  rw [fourierCoeff_parseval] at he
  calc
    _ ≤ ε ^ 2 * ((∑ x, ‖centeredOccupied S x‖ ^ 2) / (p : ℝ)) := h
    _ ≤ ε ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (sq_nonneg ε)

end
end Nice11
