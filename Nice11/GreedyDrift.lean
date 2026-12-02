import Nice11.GreedyRowEstimates

/-! Stage 10B3: conditional drift of the actual two-digit Fourier increment.
    All averages are over successful children, with their exact row counts.
    The old mask is fixed before the first child is sampled. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 4000000

variable {p : ℕ} [NeZero p]

/-- Higher root digits leave the old free-label indicator unchanged. -/
theorem freeIndicator_child_prefix (r t j : ℕ) :
    occupiedIndicator (freeLabels p (r+t*p^j) j) =
      occupiedIndicator (freeLabels p r j) := by
  funext x
  simp only [freeLabels_indicator]
  rw [availableDigit_child_prefix r t j j (le_refl _)]

/-- Sum over successful root digits by their bijective square labels. -/
theorem successfulDigit_label_sum (r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) (f : ZMod p → ℂ) :
    (∑ t ∈ successfulDigits p r j, f (nextSquare p r t.val j)) =
      ∑ x ∈ successfulLabels p (usedLabels p r j) (offset p r j), f x := by
  let e := squareNextEquiv p r j hp hp8 hj hr
  have hmem (t : Fin p) : t ∈ successfulDigits p r j ↔
      e t ∈ successfulLabels p (usedLabels p r j) (offset p r j) :=
    successful_digit_label_iff p r j hp hp8 hj hr hv t
  have h : (successfulDigits p r j).image e =
      successfulLabels p (usedLabels p r j) (offset p r j) := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hy
      rw [← he]
      exact (hmem t).1 ht
    · intro hy
      refine Finset.mem_image.mpr ⟨e.symm y, (hmem _).2 ?_, e.apply_symm_apply y⟩
      simpa only [e.apply_symm_apply] using hy
  rw [← h, Finset.sum_image (fun _ _ _ _ hab => e.injective hab)] <;> rfl

/-- The unnormalized Fourier mass removed by an actual successful digit pair. -/
def pairCharacter (r t j : ℕ) (a : ZMod p) : ℂ :=
  digitCharacter a (nextSquare p r t j) + digitCharacter a (nextCube p r t j)

theorem pairCharacter_norm (r t j : ℕ) (a : ZMod p) :
    ‖pairCharacter r t j a‖ ≤ 2 := by
  unfold pairCharacter
  calc
    _ ≤ ‖digitCharacter a (nextSquare p r t j)‖ +
        ‖digitCharacter a (nextCube p r t j)‖ := norm_add_le _ _
    _ = 2 := by rw [digitCharacter_norm, digitCharacter_norm]; norm_num

/-- Exact mean of the next pair under the uniform successful-child law. -/
def pairRowMean (r j : ℕ) (a : ZMod p) : ℂ :=
  (∑ t ∈ successfulDigits p r j, pairCharacter r t.val j a) /
    ((successfulDigits p r j).card : ℂ)

/-- The normalized row numerator is controlled by two modulated correlations. -/
theorem pairRow_numerator_bound (r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) (a : ZMod p) :
    ‖(∑ t ∈ successfulDigits p r j, pairCharacter r t.val j a) / (p : ℂ)‖ ≤
      ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) a)
        (occupiedIndicator (freeLabels p r j)) (offset p r j)‖ +
      ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) (3*a))
        (occupiedIndicator (freeLabels p r j)) (offset p r j)‖ + 2 / (p : ℝ) := by
  let S := usedLabels p r j
  let c := offset p r j
  let L := successfulLabels p S c
  have he (t : Fin p) : pairCharacter r t.val j a =
      digitCharacter a (nextSquare p r t.val j) +
        digitCharacter a c * digitCharacter (3*a) (nextSquare p r t.val j) := by
    unfold pairCharacter
    have hc : nextCube p r t.val j = 3 * nextSquare p r t.val j + c :=
      affine_digit_pair p r t.val j hp.pos hj hr
    rw [hc, digitCharacter_affine]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [successfulDigit_label_sum r j hp hp8 hj hr hv (digitCharacter a),
      successfulDigit_label_sum r j hp hp8 hj hr hv (digitCharacter (3*a))]
  change ‖((∑ x ∈ L, digitCharacter a x) +
      digitCharacter a c * (∑ x ∈ L, digitCharacter (3*a) x)) / (p : ℂ)‖ ≤ _
  rw [add_div, mul_div_assoc]
  have h1 := successfulLabel_character_bound S c a hp hp8
  have h2 := successfulLabel_character_bound S c (3*a) hp hp8
  calc
    _ ≤ ‖(∑ x ∈ L, digitCharacter a x) / (p : ℂ)‖ +
        ‖digitCharacter a c * ((∑ x ∈ L, digitCharacter (3*a) x) / (p : ℂ))‖ :=
      norm_add_le _ _
    _ = ‖(∑ x ∈ L, digitCharacter a x) / (p : ℂ)‖ +
        ‖(∑ x ∈ L, digitCharacter (3*a) x) / (p : ℂ)‖ := by
      rw [norm_mul, digitCharacter_norm, one_mul]
    _ ≤ _ := by
      change ‖(∑ x ∈ L, digitCharacter a x) / (p : ℂ)‖ ≤
        ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) a)
          (occupiedIndicator (freeLabels p r j)) c‖ + 1/(p : ℝ) at h1
      change ‖(∑ x ∈ L, digitCharacter (3*a) x) / (p : ℂ)‖ ≤
        ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) (3*a))
          (occupiedIndicator (freeLabels p r j)) c‖ + 1/(p : ℝ) at h2
      calc
        _ ≤ (‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) a)
              (occupiedIndicator (freeLabels p r j)) c‖ + 1/(p : ℝ)) +
            (‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) (3*a))
              (occupiedIndicator (freeLabels p r j)) c‖ + 1/(p : ℝ)) := add_le_add h1 h2
        _ = _ := by dsimp only [c]; ring

/-- Normalize the previous bound by the actual number of successful children. -/
theorem pairRowMean_bound (r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) (a : ZMod p)
    (γ : ℝ) (hγ : 0 < γ)
    (hcard : γ * (p : ℝ) ≤ ((successfulDigits p r j).card : ℝ)) :
    ‖pairRowMean r j a‖ ≤
      (‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) a)
        (occupiedIndicator (freeLabels p r j)) (offset p r j)‖ +
      ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) (3*a))
        (occupiedIndicator (freeLabels p r j)) (offset p r j)‖ + 2 / (p : ℝ)) / γ := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h := pairRow_numerator_bound r j hp hp8 hj hr hv a
  rw [norm_div, Complex.norm_natCast] at h
  unfold pairRowMean
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ ‖∑ t ∈ successfulDigits p r j, pairCharacter r t.val j a‖ / (γ * (p : ℝ)) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hγ hpR) hcard
    _ = (‖∑ t ∈ successfulDigits p r j, pairCharacter r t.val j a‖ / (p : ℝ)) / γ := by
      rw [div_div, mul_comm (p : ℝ) γ]
    _ ≤ _ := div_le_div_of_nonneg_right h hγ.le

/-- Replacing the updated mask by the previous mask costs at most 4/p. -/
theorem childModulated_norm_bound (r t j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hv : valid p (r+t*p^j) (j+1)) (a c : ZMod p) :
    ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p (r+t*p^j) (j+1))) a)
      (occupiedIndicator (freeLabels p (r+t*p^j) (j+1))) c‖ ≤
    ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) a)
      (occupiedIndicator (freeLabels p r j)) c‖ + 4/(p : ℝ) := by
  let A := affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r j)) a)
    (occupiedIndicator (freeLabels p r j)) c
  let B := affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p (r+t*p^j) (j+1))) a)
    (occupiedIndicator (freeLabels p (r+t*p^j) (j+1))) c
  have h := freeModulated_adjacent (r+t*p^j) j hv hp hp8 a c
  rw [freeIndicator_child_prefix r t j] at h
  change ‖A-B‖ ≤ 4/(p : ℝ) at h
  change ‖B‖ ≤ ‖A‖ + 4/(p : ℝ)
  calc
    _ = ‖A + (B-A)‖ := by congr 1; ring
    _ ≤ ‖A‖ + ‖B-A‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_sub_rev]; exact add_le_add (le_refl ‖A‖) h

/-- Elementary averaging of a two-function bound with a constant error. -/
theorem mean_two_add_bound {T : Type*} (A : Finset T) (f g h : T → ℝ)
    (B C D γ : ℝ) (hA : 0 < (A.card : ℝ)) (hγ : 0 < γ)
    (hpt : ∀ t ∈ A, f t ≤ (g t + h t + D)/γ)
    (hg : (∑ t ∈ A, g t)/(A.card : ℝ) ≤ B)
    (hh : (∑ t ∈ A, h t)/(A.card : ℝ) ≤ C) :
    (∑ t ∈ A, f t)/(A.card : ℝ) ≤ (B+C+D)/γ := by
  have hs := Finset.sum_le_sum hpt
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hh' := (div_le_iff₀ hA).mp hh
  have hg' := (div_le_iff₀ hA).mp hg
  have hn : (∑ t ∈ A, g t) + (∑ t ∈ A, h t) + (A.card : ℝ)*D ≤
      (B+C+D)*(A.card : ℝ) := by linarith
  apply (div_le_iff₀ hA).2
  calc
    _ ≤ ((∑ t ∈ A, g t) + (∑ t ∈ A, h t) + (A.card : ℝ)*D)/γ := hs
    _ ≤ ((B+C+D)*(A.card : ℝ))/γ := div_le_div_of_nonneg_right hn hγ.le
    _ = _ := by ring

/-- Two-step conditional drift bound (indeed, a mean of row-mean norms).
    e bounds all nonzero Fourier coefficients of the old free mask.
    γ bounds the successful fraction of both rows. -/
theorem pairRowMean_child_average (r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n+2)) (a : ZMod p) (ha : a ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) (γ e : ℝ) (hγ : 0 < γ) (he : 0 < e)
    (hcard : γ * (p : ℝ) ≤ ((successfulDigits p r (n+2)).card : ℝ))
    (hnext : ∀ t ∈ successfulDigits p r (n+2),
      γ * (p : ℝ) ≤ ((successfulDigits p (r+t.val*p^(n+2)) (n+3)).card : ℝ))
    (hcoeff : ∀ b : ZMod p, b ≠ 0 →
      ‖fourierCoeff (occupiedIndicator (freeLabels p r (n+2))) b‖ ≤ e) :
    (∑ t ∈ successfulDigits p r (n+2), ‖pairRowMean (r+t.val*p^(n+2)) (n+3) a‖) /
      ((successfulDigits p r (n+2)).card : ℝ) ≤ (24*e/γ + 10/(p : ℝ))/γ := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let A := successfulDigits p r (n+2)
  let c (t : Fin p) := offset p (r+t.val*p^(n+2)) (n+3)
  let g (b : ZMod p) (t : Fin p) :=
    ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r (n+2))) b)
      (occupiedIndicator (freeLabels p r (n+2))) (c t)‖
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA : 0 < (A.card : ℝ) := (mul_pos hγ hpR).trans_le hcard
  have hg := successfulOffset_modulated_mean r n hp hp8 hr hv a ha h3 γ e hγ he hcard hcoeff
  have hh := successfulOffset_modulated_mean r n hp hp8 hr hv (3*a)
    (mul_ne_zero h3 ha) h3 γ e hγ he hcard hcoeff
  have hpt (t : Fin p) (ht : t ∈ A) :
      ‖pairRowMean (r+t.val*p^(n+2)) (n+3) a‖ ≤ (g a t+g (3*a) t+10/(p : ℝ))/γ := by
    let s := r+t.val*p^(n+2)
    have hs : valid p s (n+3) := (mem_successfulDigits p r (n+2) t).mp ht
    have hs2 : s % p = 2 := by
      change (r+t.val*p^(n+2)) % p = 2
      rw [child_units p r t.val (n+2) (by omega), hr]
    have hb := pairRowMean_bound s (n+3) hp hp8 (by omega) hs2 hs a γ hγ (hnext t ht)
    have h1 := childModulated_norm_bound r t.val (n+2) hp hp8 hs a (c t)
    have h2 := childModulated_norm_bound r t.val (n+2) hp hp8 hs (3*a) (c t)
    change ‖pairRowMean s (n+3) a‖ ≤ _
    apply hb.trans
    apply div_le_div_of_nonneg_right _ hγ.le
    change ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p s (n+3))) a)
      (occupiedIndicator (freeLabels p s (n+3))) (c t)‖ +
      ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p s (n+3))) (3*a))
      (occupiedIndicator (freeLabels p s (n+3))) (c t)‖ + 2/(p : ℝ) ≤ _
    change ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p s (n+3))) a)
      (occupiedIndicator (freeLabels p s (n+3))) (c t)‖ ≤ g a t + 4/(p : ℝ) at h1
    change ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p s (n+3))) (3*a))
      (occupiedIndicator (freeLabels p s (n+3))) (c t)‖ ≤ g (3*a) t + 4/(p : ℝ) at h2
    calc
      _ ≤ (g a t + 4/(p : ℝ)) + (g (3*a) t + 4/(p : ℝ)) + 2/(p : ℝ) :=
        add_le_add (add_le_add h1 h2) (le_refl _)
      _ = _ := by ring
  have h := mean_two_add_bound A (fun t => ‖pairRowMean (r+t.val*p^(n+2)) (n+3) a‖)
    (g a) (g (3*a)) (12*e/γ) (12*e/γ) (10/(p : ℝ)) γ hA hγ hpt hg hh
  convert h using 1 <;> ring

/-- Actual two-step conditional expectation, bounded by the stronger norm average. -/
theorem pairRowMean_child_drift (r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n+2)) (a : ZMod p) (ha : a ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) (γ e : ℝ) (hγ : 0 < γ) (he : 0 < e)
    (hcard : γ * (p : ℝ) ≤ ((successfulDigits p r (n+2)).card : ℝ))
    (hnext : ∀ t ∈ successfulDigits p r (n+2),
      γ * (p : ℝ) ≤ ((successfulDigits p (r+t.val*p^(n+2)) (n+3)).card : ℝ))
    (hcoeff : ∀ b : ZMod p, b ≠ 0 →
      ‖fourierCoeff (occupiedIndicator (freeLabels p r (n+2))) b‖ ≤ e) :
    ‖(∑ t ∈ successfulDigits p r (n+2), pairRowMean (r+t.val*p^(n+2)) (n+3) a) /
      ((successfulDigits p r (n+2)).card : ℂ)‖ ≤ (24*e/γ + 10/(p : ℝ))/γ := by
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ (∑ t ∈ successfulDigits p r (n+2), ‖pairRowMean (r+t.val*p^(n+2)) (n+3) a‖) /
      ((successfulDigits p r (n+2)).card : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
    _ ≤ _ := pairRowMean_child_average r n hp hp8 hr hv a ha h3 γ e hγ he hcard hnext hcoeff

end
end Nice11
