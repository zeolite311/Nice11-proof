import Nice11.TreeMoments

/-! Stage 10B1: correlation estimates for the available-label process.
    Using the complement of the occupied set allows the existing Fourier
    energy estimates to be applied directly to the successful-pair mask. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 4000000

variable {p : ℕ} [NeZero p]

/-- Available labels, viewed as a finite subset of the digit alphabet. -/
def freeLabels (p : ℕ) [NeZero p] (r j : ℕ) : Finset (ZMod p) := Finset.univ \ usedLabels p r j

/-- Character convention agrees with the existing normalized DFT. -/
def digitCharacter (a x : ZMod p) : ℂ := ZMod.stdAddChar (-(x * a))

theorem freeLabels_indicator (r j : ℕ) (x : ZMod p) :
    occupiedIndicator (freeLabels p r j) x = (availableDigit p r j x : ℂ) := by
  by_cases h : x ∈ usedLabels p r j <;>
    simp [freeLabels, occupiedIndicator, availableDigit, h]

theorem digitCharacter_norm (a x : ZMod p) : ‖digitCharacter a x‖ = 1 :=
  char_norm_one _

theorem digitCharacter_affine (a c x : ZMod p) :
    digitCharacter a (3*x+c) = digitCharacter a c * digitCharacter (3*a) x := by
  unfold digitCharacter
  rw [← AddChar.map_add_eq_mul]
  congr 1 <;> ring

theorem digitCharacter_sum_zero (a : ZMod p) (ha : a ≠ 0) :
    (∑ x : ZMod p, digitCharacter a x) = 0 := by
  have hn : -a ≠ 0 := neg_ne_zero.mpr ha
  have h : (∑ x : ZMod p, ZMod.stdAddChar ((-a) * x)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hn)
  simpa only [digitCharacter, neg_mul, mul_comm a] using h

/-- The single possible fixed point of the affine pair map. -/
theorem affine_fixed_card (hp : Nat.Prime p) (hp8 : 8 < p) (c : ZMod p) :
    (Finset.univ.filter (fun x : ZMod p => x = 3*x+c)).card ≤ 1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(2 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by simpa using h
    have hm := nat_mod_eq_of_zmod_eq p 2 0 h'
    rw [Nat.mod_eq_of_lt (show 2 < p by omega), Nat.zero_mod] at hm
    omega
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' : a = 3*a+c := (Finset.mem_filter.mp ha).2
  have hb' : b = 3*b+c := (Finset.mem_filter.mp hb).2
  have hm : (2 : ZMod p) * (a-b) = 0 := by linear_combination -ha' + hb'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h2)

/-- Removing the collision changes a bounded character sum by at most one. -/
theorem successfulLabel_sum_error (S : Finset (ZMod p)) (c : ZMod p)
    (f : ZMod p → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hp : Nat.Prime p) (hp8 : 8 < p) :
    ‖(∑ x ∈ successfulLabels p S c, f x) -
      ∑ x : ZMod p, f x * occupiedIndicator (Finset.univ \ S) x *
        occupiedIndicator (Finset.univ \ S) (3*x+c)‖ ≤ 1 := by
  let A : Finset (ZMod p) := Finset.univ \ S
  let F : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x = 3*x+c)
  let g : ZMod p → ℂ := fun x => f x * occupiedIndicator A x * occupiedIndicator A (3*x+c)
  have hpt (x : ZMod p) :
      (if x ∈ successfulLabels p S c then f x else 0) - g x =
        if x = 3*x+c then -g x else 0 := by
    by_cases he : x = 3*x+c
    · have hs : x ∉ successfulLabels p S c := by
        intro hm
        exact ((mem_successfulLabels p S c x).mp hm).2.2 he
      rw [if_neg hs, if_pos he, zero_sub]
    · have hs : x ∈ successfulLabels p S c ↔ x ∉ S ∧ 3*x+c ∉ S := by
        constructor
        · intro hm
          have hh := (mem_successfulLabels p S c x).mp hm
          exact ⟨hh.1, hh.2.1⟩
        · intro hm
          exact (mem_successfulLabels p S c x).mpr ⟨hm.1, hm.2, he⟩
      rw [if_neg he]
      by_cases hx : x ∈ S <;> by_cases hz : 3*x+c ∈ S <;>
        simp [hs, g, A, occupiedIndicator, hx, hz]
  have heq : (∑ x ∈ successfulLabels p S c, f x) - (∑ x, g x) =
      ∑ x ∈ F, -g x := by
    calc
      _ = ∑ x : ZMod p, ((if x ∈ successfulLabels p S c then f x else 0) - g x) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        have h : (Finset.univ.filter (fun x => x ∈ successfulLabels p S c)) =
            successfulLabels p S c := by ext x; simp
        rw [h]
      _ = _ := by simp only [hpt, F, Finset.sum_filter]
  change ‖(∑ x ∈ successfulLabels p S c, f x) - (∑ x, g x)‖ ≤ 1
  rw [heq]
  calc
    _ ≤ ∑ x ∈ F, ‖-g x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ F, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      simp only [norm_neg, g, norm_mul]
      calc
        _ ≤ 1 * 1 * 1 := mul_le_mul
          (mul_le_mul (hf x) (occupiedIndicator_norm_le A x) (norm_nonneg _) (by norm_num))
          (occupiedIndicator_norm_le A (3*x+c)) (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    _ ≤ 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast affine_fixed_card hp hp8 c

/-- L1 stability for a modulated affine correlation of bounded masks. -/
theorem modulatedCorrelation_l1 (f g : ZMod p → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hp : Nat.Prime p) (hp8 : 8 < p) (a c : ZMod p) :
    ‖affineCorrelation 3 (modulateDigit f a) f c -
      affineCorrelation 3 (modulateDigit g a) g c‖ ≤
        (2 * ∑ x, ‖f x - g x‖) / (p : ℝ) := by
  rw [affineCorrelation, affineCorrelation, ← sub_div, ← Finset.sum_sub_distrib,
    norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  calc
    _ ≤ ∑ x, ‖modulateDigit f a x * f (3*x+c) -
        modulateDigit g a x * g (3*x+c)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖f x - g x‖ + ‖f (3*x+c) - g (3*x+c)‖) := by
      apply Finset.sum_le_sum
      intro x _
      have he : modulateDigit f a x * f (3*x+c) - modulateDigit g a x * g (3*x+c) =
          digitCharacter a x * ((f x-g x)*f (3*x+c) + g x*(f (3*x+c)-g (3*x+c))) := by
        unfold modulateDigit digitCharacter
        ring
      rw [he, norm_mul, digitCharacter_norm, one_mul]
      calc
        _ ≤ ‖(f x-g x)*f (3*x+c)‖ + ‖g x*(f (3*x+c)-g (3*x+c))‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul, norm_mul]
          exact add_le_add
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf (3*x+c)) (norm_nonneg (f x-g x)))
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg x) (norm_nonneg (f (3*x+c)-g (3*x+c))))
    _ = _ := by
      rw [Finset.sum_add_distrib, affineLabel_sum hp hp8 c (fun x => ‖f x-g x‖)]
      ring

/-- Exactly two available labels are removed at each valid extension. -/
theorem freeIndicator_adjacent (r j : ℕ) (hv : valid p r (j+1)) :
    (∑ x : ZMod p, ‖occupiedIndicator (freeLabels p r j) x -
      occupiedIndicator (freeLabels p r (j+1)) x‖) = 2 := by
  simp only [freeLabels_indicator, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [availableDigit_l1 r j (j+1) (by omega) hv, Nat.cast_add, Nat.cast_one]
  ring

theorem freeModulated_adjacent (r j : ℕ) (hv : valid p r (j+1))
    (hp : Nat.Prime p) (hp8 : 8 < p) (a c : ZMod p) :
    ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) a)
        (occupiedIndicator (freeLabels p r j)) c -
      affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r (j+1))) a)
        (occupiedIndicator (freeLabels p r (j+1))) c‖ ≤ 4 / (p : ℝ) := by
  have h := modulatedCorrelation_l1 (occupiedIndicator (freeLabels p r j))
    (occupiedIndicator (freeLabels p r (j+1))) (occupiedIndicator_norm_le _) (occupiedIndicator_norm_le _)
    hp hp8 a c
  rw [freeIndicator_adjacent r j hv] at h
  convert h using 1 <;> ring

theorem freeCoeff_adjacent (r j : ℕ) (hv : valid p r (j+1)) (a : ZMod p) :
    ‖fourierCoeff (occupiedIndicator (freeLabels p r j)) a -
      fourierCoeff (occupiedIndicator (freeLabels p r (j+1))) a‖ ≤ 2 / (p : ℝ) := by
  have h := fourierCoeff_l1_difference (occupiedIndicator (freeLabels p r j))
    (occupiedIndicator (freeLabels p r (j+1))) a
  rwa [freeIndicator_adjacent r j hv] at h

/-- The empty-depth mask is the full alphabet, so its nonzero modes vanish. -/
theorem freeCoeff_zero_depth (r : ℕ) (a : ZMod p) (ha : a ≠ 0) :
    fourierCoeff (occupiedIndicator (freeLabels p r 0)) a = 0 := by
  have h (x : ZMod p) : occupiedIndicator (freeLabels p r 0) x = 1 := by
    rw [freeLabels_indicator, availableDigit_zero_depth] <;> norm_num
  rw [fourierCoeff_formula]
  simp only [h, mul_one]
  change (∑ x : ZMod p, digitCharacter a x) / (p : ℂ) = 0
  rw [digitCharacter_sum_zero a ha, zero_div]

end
end Nice11
