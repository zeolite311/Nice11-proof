import Nice11.GreedyCorrelations

/-! Stage 10B2: finite row estimates for the greedy lower bound. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 4000000

variable {p : ℕ} [NeZero p]

/-- A bounded-fiber map transfers a nonnegative sum with at most the fiber multiplicity. -/
theorem boundedFiber_sum {T U : Type*} [Fintype U] (A : Finset T)
    (f : T → U) (g : U → ℝ) (D : ℕ) (hg : ∀ x, 0 ≤ g x)
    (hD : ∀ x, (A.filter (fun t => f t = x)).card ≤ D) :
    (∑ t ∈ A, g (f t)) ≤ (D : ℝ) * ∑ x, g x := by
  classical
  have hf : ∀ t ∈ A, f t ∈ (Finset.univ : Finset U) := fun _ _ => Finset.mem_univ _
  have he := Finset.sum_fiberwise_of_maps_to hf (fun t => g (f t))
  rw [← he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hinner : (∑ t ∈ A.filter (fun t => f t = x), g (f t)) =
      ((A.filter (fun t => f t = x)).card : ℝ) * g x := by
    calc
      _ = ∑ _t ∈ A.filter (fun t => f t = x), g x := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hinner]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x) (hg x)

/-- A convenient first-moment estimate from a second-moment estimate. -/
theorem finite_norm_mean_bound (f : ZMod p → ℂ) (e : ℝ) (he : 0 < e)
    (h : (∑ x, ‖f x‖ ^ 2) / (p : ℝ) ≤ 2 * e ^ 2) :
    (∑ x, ‖f x‖) / (p : ℝ) ≤ 3 * e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hpt (x : ZMod p) : ‖f x‖ ≤ e + ‖f x‖ ^ 2 / e := by
    have hx := (sq_nonneg (‖f x‖ - e))
    have hmul : ‖f x‖ * e ≤ e ^ 2 + ‖f x‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg (f x)) he.le]
    have hdiv := (le_div_iff₀ he).2 hmul
    calc
      _ ≤ (e ^ 2 + ‖f x‖ ^ 2) / e := hdiv
      _ = _ := by field_simp [he.ne'] <;> ring
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (ZMod p))) => hpt x)
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
  have hcard : Fintype.card (ZMod p) = p := by simp
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hs
  have h2 := (div_le_iff₀ hp).mp h
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ (p : ℝ) * e + (∑ x, ‖f x‖ ^ 2) / e := hs
    _ ≤ (p : ℝ) * e + (2 * e ^ 2 * (p : ℝ)) / e :=
      add_le_add (le_refl _) (div_le_div_of_nonneg_right h2 he.le)
    _ = _ := by field_simp [he.ne'] <;> ring

/-- Under the successful-child distribution, old offsets have bounded density. -/
theorem successfulOffset_mean_bound (r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n+2)) (g : ZMod p → ℝ)
    (hg : ∀ c, 0 ≤ g c) (γ : ℝ) (hγ : 0 < γ)
    (hcard : γ * (p : ℝ) ≤ ((successfulDigits p r (n+2)).card : ℝ)) :
    (∑ t ∈ successfulDigits p r (n+2), g (offset p (r+t.val*p^(n+2)) (n+3))) /
        ((successfulDigits p r (n+2)).card : ℝ) ≤
      (4 / γ) * ((∑ c, g c) / (p : ℝ)) := by
  have hR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hc : 0 < ((successfulDigits p r (n+2)).card : ℝ) :=
    (mul_pos hγ hR).trans_le hcard
  have hs := boundedFiber_sum (successfulDigits p r (n+2))
    (fun t => offset p (r+t.val*p^(n+2)) (n+3)) g 4 hg
    (by
      intro c
      apply le_trans _ (restricted_offset_bound p r n hp hp8 hr hv c
        (successfulDigits p r (n+2)))
      apply Finset.card_le_card
      intro t ht
      simp only [Finset.mem_filter] at ht ⊢
      exact ht)
  have hgS : 0 ≤ ∑ c, g c := Finset.sum_nonneg (fun c _ => hg c)
  calc
    _ ≤ (4 * ∑ c, g c) / ((successfulDigits p r (n+2)).card : ℝ) :=
      div_le_div_of_nonneg_right (by simpa using hs) hc.le
    _ ≤ (4 * ∑ c, g c) / (γ * (p : ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hgS) (mul_pos hγ hR) hcard
    _ = _ := by field_simp [hγ.ne', hR.ne'] <;> ring

/-- The modulated old-mask correlation is small on average under greedy extension. -/
theorem successfulOffset_modulated_mean (r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n+2)) (a : ZMod p) (ha : a ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) (γ e : ℝ) (hγ : 0 < γ) (he : 0 < e)
    (hcard : γ * (p : ℝ) ≤ ((successfulDigits p r (n+2)).card : ℝ))
    (hcoeff : ∀ b : ZMod p, b ≠ 0 →
      ‖fourierCoeff (occupiedIndicator (freeLabels p r (n+2))) b‖ ≤ e) :
    (∑ t ∈ successfulDigits p r (n+2),
      ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r (n+2))) a)
        (occupiedIndicator (freeLabels p r (n+2))) (offset p (r+t.val*p^(n+2)) (n+3))‖) /
        ((successfulDigits p r (n+2)).card : ℝ) ≤ 12 * e / γ := by
  let f := affineCorrelation 3 (modulateDigit (occupiedIndicator (freeLabels p r (n+2))) a)
    (occupiedIndicator (freeLabels p r (n+2)))
  have hE : (∑ c, ‖f c‖ ^ 2) / (p : ℝ) ≤ 2 * e ^ 2 :=
    modulatedOccupied_energy_bound (freeLabels p r (n+2)) 3 a e hp h3 ha he.le hcoeff
  have hM := finite_norm_mean_bound f e he hE
  calc
    _ ≤ (4 / γ) * ((∑ c, ‖f c‖) / (p : ℝ)) :=
      successfulOffset_mean_bound r n hp hp8 hr hv (fun c => ‖f c‖)
        (fun c => norm_nonneg _) γ hγ hcard
    _ ≤ (4 / γ) * (3 * e) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

/-- The centered overlap is also small on average under greedy extension. -/
theorem successfulOffset_overlap_mean (r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n+2))
    (h3 : (3 : ZMod p) ≠ 0) (γ e : ℝ) (hγ : 0 < γ) (he : 0 < e)
    (hcard : γ * (p : ℝ) ≤ ((successfulDigits p r (n+2)).card : ℝ))
    (hcoeff : ∀ b : ZMod p, b ≠ 0 →
      ‖fourierCoeff (occupiedIndicator (freeLabels p r (n+2))) b‖ ≤ e) :
    (∑ t ∈ successfulDigits p r (n+2),
      ‖affineCorrelation 3 (occupiedIndicator (freeLabels p r (n+2)))
        (occupiedIndicator (freeLabels p r (n+2))) (offset p (r+t.val*p^(n+2)) (n+3)) -
        (occupiedDensity (freeLabels p r (n+2)) : ℂ)^2‖) /
        ((successfulDigits p r (n+2)).card : ℝ) ≤ 12 * e / γ := by
  let S := freeLabels p r (n+2)
  let f : ZMod p → ℂ := fun c => affineCorrelation 3 (occupiedIndicator S)
    (occupiedIndicator S) c - (occupiedDensity S : ℂ)^2
  have hE : (∑ c, ‖f c‖ ^ 2) / (p : ℝ) ≤ e ^ 2 :=
    occupiedOverlap_energy_bound S 3 e hp h3 he.le hcoeff
  have hE' : (∑ c, ‖f c‖ ^ 2) / (p : ℝ) ≤ 2 * e ^ 2 :=
    hE.trans (by nlinarith [sq_nonneg e])
  have hM := finite_norm_mean_bound f e he hE'
  calc
    _ ≤ (4 / γ) * ((∑ c, ‖f c‖) / (p : ℝ)) :=
      successfulOffset_mean_bound r n hp hp8 hr hv (fun c => ‖f c‖)
        (fun c => norm_nonneg _) γ hγ hcard
    _ ≤ (4 / γ) * (3 * e) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

/-- Successful-label character sum, normalized by the alphabet size. -/
theorem successfulLabel_character_bound (S : Finset (ZMod p)) (c a : ZMod p)
    (hp : Nat.Prime p) (hp8 : 8 < p) :
    ‖(∑ x ∈ successfulLabels p S c, digitCharacter a x) / (p : ℂ)‖ ≤
      ‖affineCorrelation 3 (modulateDigit (occupiedIndicator (Finset.univ \ S)) a)
        (occupiedIndicator (Finset.univ \ S)) c‖ + 1 / (p : ℝ) := by
  let A := Finset.univ \ S
  let u : ℂ := ∑ x ∈ successfulLabels p S c, digitCharacter a x
  let v : ℂ := ∑ x, digitCharacter a x * occupiedIndicator A x * occupiedIndicator A (3*x+c)
  have he : ‖u-v‖ ≤ 1 := successfulLabel_sum_error S c (digitCharacter a)
    (fun x => (digitCharacter_norm a x).le) hp hp8
  have hu : ‖u‖ ≤ ‖v‖ + 1 := by
    calc
      _ = ‖v + (u-v)‖ := by congr 1; ring
      _ ≤ ‖v‖ + ‖u-v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) he
  change ‖u / (p : ℂ)‖ ≤ ‖v / (p : ℂ)‖ + 1 / (p : ℝ)
  simp only [norm_div, Complex.norm_natCast]
  rw [← add_div]
  exact div_le_div_of_nonneg_right hu (Nat.cast_nonneg p)

/-- Successful-label count differs from the unexcluded pair overlap by at most one. -/
theorem successfulLabel_density_error (S : Finset (ZMod p)) (c : ZMod p)
    (hp : Nat.Prime p) (hp8 : 8 < p) :
    ‖((successfulLabels p S c).card : ℂ) / (p : ℂ) -
      affineCorrelation 3 (occupiedIndicator (Finset.univ \ S))
        (occupiedIndicator (Finset.univ \ S)) c‖ ≤ 1 / (p : ℝ) := by
  have he := successfulLabel_sum_error S c (fun _ => (1 : ℂ)) (fun _ => by simp) hp hp8
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at he
  rw [affineCorrelation, ← sub_div, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg p)

end
end Nice11
