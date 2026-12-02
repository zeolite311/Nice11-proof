import Nice11.PathWeights
import Mathlib.Analysis.Fourier.ZMod

/-! Stage 4A: normalized Fourier analysis on the finite digit alphabet. -/

open scoped BigOperators

namespace Nice11

noncomputable section

variable {p : ℕ} [NeZero p]

/-- Normalization used in the informal proof: counting DFT divided by p. -/
def fourierCoeff (f : ZMod p → ℂ) (a : ZMod p) : ℂ :=
  ZMod.dft f a / (p : ℂ)

/-- Affine correlation, averaged over the square digit. -/
def affineCorrelation (s : ZMod p) (f g : ZMod p → ℂ) (c : ZMod p) : ℂ :=
  (∑ x : ZMod p, f x * g (s * x + c)) / (p : ℂ)

theorem char_norm_one (x : ZMod p) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem char_conj (x : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply,
    ← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem fourierCoeff_zero (f : ZMod p → ℂ) :
    fourierCoeff f 0 = (∑ x, f x) / (p : ℂ) := by
  rw [fourierCoeff, ZMod.dft_apply_zero]

theorem fourierCoeff_formula (f : ZMod p → ℂ) (a : ZMod p) :
    fourierCoeff f a = (∑ x, ZMod.stdAddChar (-(x * a)) * f x) / (p : ℂ) := by
  simp only [fourierCoeff, ZMod.dft_apply, smul_eq_mul]

/-- Bilinear symmetry of the counting DFT. -/
theorem dft_pairing (f g : ZMod p → ℂ) :
    (∑ a, ZMod.dft f a * g a) = ∑ x, f x * ZMod.dft g x := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm x a]
  ring

/-- Conjugating a Fourier coefficient reverses its frequency. -/
theorem dft_conjugate (f : ZMod p → ℂ) (a : ZMod p) :
    (starRingEnd ℂ) (ZMod.dft f a) =
      ZMod.dft (fun x => (starRingEnd ℂ) (f x)) (-a) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, char_conj, mul_neg, neg_neg]

/-- Parseval for the counting DFT, derived from Mathlib's inversion formula. -/
theorem dft_parseval (f : ZMod p → ℂ) :
    (∑ a, ‖ZMod.dft f a‖ ^ 2) = (p : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have h (x : ZMod p) :
      ZMod.dft (fun a => (starRingEnd ℂ) (ZMod.dft f a)) x =
        (p : ℂ) * (starRingEnd ℂ) (f x) := by
    have hi : ZMod.dft (ZMod.dft f) (-x) = (p : ℂ) * f x := by
      have he := congrFun (ZMod.dft_dft f) (-x)
      simpa only [neg_neg, smul_eq_mul] using he
    have hc := dft_conjugate (ZMod.dft f) (-x)
    rw [neg_neg, hi, map_mul, map_natCast] at hc
    exact hc.symm
  have he := dft_pairing f (fun a => (starRingEnd ℂ) (ZMod.dft f a))
  simp only [h] at he
  have he' : (∑ a, (‖ZMod.dft f a‖ ^ 2 : ℝ) : ℝ) =
      (p : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    have hc : (∑ a, ((‖ZMod.dft f a‖ ^ 2 : ℝ) : ℂ)) =
        (p : ℂ) * ∑ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = ∑ a, ZMod.dft f a * (starRingEnd ℂ) (ZMod.dft f a) := by
          simp only [Complex.mul_conj, Complex.sq_norm]
        _ = ∑ x, f x * ((p : ℂ) * (starRingEnd ℂ) (f x)) := he
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Complex.sq_norm, ← Complex.mul_conj]
          ring
    exact_mod_cast hc
  exact he'

/-- Parseval with the normalization of our manuscript. -/
theorem fourierCoeff_parseval (f : ZMod p → ℂ) :
    (∑ a, ‖fourierCoeff f a‖ ^ 2) = (∑ x, ‖f x‖ ^ 2) / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  calc
    _ = ∑ a, ‖ZMod.dft f a‖ ^ 2 / (p : ℝ) ^ 2 := by
      simp only [fourierCoeff, norm_div, Complex.norm_natCast, div_pow]
    _ = (∑ a, ‖ZMod.dft f a‖ ^ 2) / (p : ℝ) ^ 2 := by
      rw [Finset.sum_div]
    _ = _ := by rw [dft_parseval]; field_simp <;> ring

/-- Reindexing a translated Fourier sum, retaining its exact phase. -/
theorem dft_translate (g : ZMod p → ℂ) (b a : ZMod p) :
    (∑ c, ZMod.stdAddChar (-(c * a)) * g (b + c)) =
      ZMod.stdAddChar (b * a) * ZMod.dft g a := by
  rw [ZMod.dft_apply, Finset.mul_sum]
  simp only [smul_eq_mul]
  let e : ZMod p ≃ ZMod p := {
    toFun := fun c => b + c
    invFun := fun x => x - b
    left_inv := fun c => by ring
    right_inv := fun x => by ring }
  apply Fintype.sum_equiv e
  intro c
  change ZMod.stdAddChar (-(c * a)) * g (b + c) =
    ZMod.stdAddChar (b * a) * (ZMod.stdAddChar (-((b + c) * a)) * g (b + c))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2 <;> ring

/-- Transform of the unnormalized affine correlation. No slope assumptions are needed. -/
theorem dft_affine_sum (s : ZMod p) (f g : ZMod p → ℂ) (a : ZMod p) :
    ZMod.dft (fun c => ∑ x, f x * g (s * x + c)) a =
      ZMod.dft f (-(s * a)) * ZMod.dft g a := by
  rw [ZMod.dft_apply (fun c => ∑ x, f x * g (s * x + c)) a]
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, f x * (∑ c, ZMod.stdAddChar (-(c * a)) * g (s * x + c)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = ∑ x, f x * (ZMod.stdAddChar ((s * x) * a) * ZMod.dft g a) := by
      simp only [dft_translate]
    _ = _ := by
      rw [ZMod.dft_apply f, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp only [smul_eq_mul]
      have h : (s * x) * a = -(x * -(s * a)) := by ring
      rw [h]
      ring

/-- The key normalized affine-correlation identity. -/
theorem fourierCoeff_affineCorrelation (s : ZMod p) (f g : ZMod p → ℂ) (a : ZMod p) :
    fourierCoeff (affineCorrelation s f g) a =
      fourierCoeff f (-(s * a)) * fourierCoeff g a := by
  have hfun : affineCorrelation s f g =
      fun c => (∑ x, f x * g (s * x + c)) * (p : ℂ)⁻¹ := by
    funext c
    exact div_eq_mul_inv _ _
  change ZMod.dft (affineCorrelation s f g) a / (p : ℂ) =
    (ZMod.dft f (-(s * a)) / (p : ℂ)) * (ZMod.dft g a / (p : ℂ))
  rw [hfun, ZMod.dft_mul_const]
  dsimp only
  rw [dft_affine_sum]
  simp only [div_eq_mul_inv]
  ring

/-- Exact mean squared correlation via Parseval. -/
theorem affineCorrelation_energy (s : ZMod p) (f g : ZMod p → ℂ) :
    (∑ c, ‖affineCorrelation s f g c‖ ^ 2) / (p : ℝ) =
      ∑ a, ‖fourierCoeff f (-(s * a))‖ ^ 2 * ‖fourierCoeff g a‖ ^ 2 := by
  rw [← fourierCoeff_parseval (affineCorrelation s f g)]
  simp only [fourierCoeff_affineCorrelation, norm_mul, mul_pow]

/-- A uniform Fourier bound gives a mean-square correlation bound.
    The centered second factor removes the zero-frequency contribution. -/
theorem affineCorrelation_energy_bound (s : ZMod p) (f g : ZMod p → ℂ)
    (ε : ℝ) (hs : s ≠ 0) (hε : 0 ≤ ε)
    (hfield : Nat.Prime p) (hg : fourierCoeff g 0 = 0)
    (hf : ∀ a : ZMod p, a ≠ 0 → ‖fourierCoeff f a‖ ≤ ε) :
    (∑ c, ‖affineCorrelation s f g c‖ ^ 2) / (p : ℝ) ≤
      ε ^ 2 * ((∑ x, ‖g x‖ ^ 2) / (p : ℝ)) := by
  letI : Fact (Nat.Prime p) := ⟨hfield⟩
  rw [affineCorrelation_energy, ← fourierCoeff_parseval g, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a = 0
  · simp [ha, hg]
  · have hb : -(s * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hs ha)
    have hh := hf _ hb
    have hsq : ‖fourierCoeff f (-(s * a))‖ ^ 2 ≤ ε ^ 2 := by
      simpa only [pow_two] using
        mul_le_mul hh hh (norm_nonneg (fourierCoeff f (-(s * a)))) hε
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end
end Nice11
