import Nice11.UpperProbability

/-! Stage 9C1: compare the depletion potential with the frozen random prediction. -/

open scoped BigOperators
namespace Nice11
noncomputable section
set_option maxHeartbeats 2000000

/-- An elementary bound for the unregularized potential, away from zero. -/
theorem depletionPotential_zero_bounds (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    -1 ≤ depletionPotential 0 q ∧ depletionPotential 0 q ≤ 0 := by
  have ht := depletionPrimitive_tangent 1 q (by norm_num) hq
  have hl := Real.log_nonpos hq.le hq1
  have hm := mul_nonpos_of_nonneg_of_nonpos hq.le hl
  unfold depletionPotential
  simp only [add_zero]
  unfold depletionPrimitive at ht ⊢
  simp only [Real.log_one, mul_zero, zero_sub, add_zero] at ht ⊢
  constructor <;> linarith

/-- Regularization raises the potential by at most 2δ on the relevant interval. -/
theorem depletionPotential_regularization (δ q : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hq : (1:ℝ)/2 ≤ q) :
    depletionPotential δ q ≤ depletionPotential 0 q + 2 * δ := by
  have hq0 : 0 < q := by linarith
  have h1 := depletionPrimitive_tangent (1+δ) 1 (by positivity) (by norm_num)
  have h2 := depletionPrimitive_tangent q (q+δ) hq0 (by positivity)
  have hl1 : Real.log (1+δ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)
    linarith
  have h_inv : q⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ hq0).2
    linarith
  have hl2 : -1 ≤ Real.log q := by
    have hh := Real.one_sub_inv_le_log_of_pos hq0
    linarith
  have hm1 := mul_le_mul_of_nonneg_left hl1 hδ.le
  have hm2 := mul_le_mul_of_nonneg_left hl2 hδ.le
  unfold depletionPotential
  simp only [add_zero]
  nlinarith only [h1, h2, hm1, hm2]

/-- Density after removing the two fixed units labels and m further labels. -/
def benchmarkDensity (p m : ℕ) : ℝ := 1 - ((m : ℝ) + 2) / (p : ℝ)

def shiftedPrediction (p m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, benchmarkDensity p i

theorem benchmarkDensity_bounds (p m : ℕ) (hp : 0 < p) (hm : 2*(m+2) ≤ p) :
    (1:ℝ)/2 ≤ benchmarkDensity p m ∧ benchmarkDensity p m ≤ 1 := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hmR : (2:ℝ)*((m:ℝ)+2) ≤ (p:ℝ) := by exact_mod_cast hm
  have hdiv : ((m:ℝ)+2)/(p:ℝ) ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ hpR).2
    linarith
  have hnon : 0 ≤ ((m:ℝ)+2)/(p:ℝ) := by positivity
  unfold benchmarkDensity
  constructor <;> linarith

/-- One discrete removal contributes at least the corresponding potential increment. -/
theorem benchmarkPotential_step (p m : ℕ) (hp : 0 < p) (hm : 2*(m+3) ≤ p) :
    (p:ℝ) * depletionPotential 0 (benchmarkDensity p (m+1)) ≤
      (p:ℝ) * depletionPotential 0 (benchmarkDensity p m) + Real.log (benchmarkDensity p m) := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq : 0 < benchmarkDensity p m := by
    have hh := (benchmarkDensity_bounds p m hp (by omega)).1
    linarith
  have hq' : 0 < benchmarkDensity p (m+1) := by
    have hh := (benchmarkDensity_bounds p (m+1) hp (by omega)).1
    linarith
  have ht := depletionPrimitive_tangent (benchmarkDensity p m) (benchmarkDensity p (m+1)) hq hq'
  have hdiff : (p:ℝ) * (benchmarkDensity p (m+1) - benchmarkDensity p m) = -1 := by
    unfold benchmarkDensity
    push_cast
    field_simp [ne_of_gt hpR] <;> ring
  have hh := mul_le_mul_of_nonneg_left ht hpR.le
  have he : (p:ℝ) * ((benchmarkDensity p (m+1) - benchmarkDensity p m) * Real.log (benchmarkDensity p m)) =
      - Real.log (benchmarkDensity p m) := by
    rw [← mul_assoc, hdiff]
    ring
  rw [mul_add, he] at hh
  unfold depletionPotential
  simp only [add_zero]
  nlinarith only [hh]

/-- The discrete benchmark dominates the exponential unregularized potential. -/
theorem shiftedPrediction_exp_lower (p m : ℕ) (hp : 0 < p) (hm : 2*(m+2) ≤ p) :
    Real.exp ((p:ℝ) * depletionPotential 0 (benchmarkDensity p m)) ≤ shiftedPrediction p m := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  induction m with
  | zero =>
    have hb := benchmarkDensity_bounds p 0 hp hm
    have hq : 0 < benchmarkDensity p 0 := by linarith [hb.1]
    have hF := (depletionPotential_zero_bounds (benchmarkDensity p 0) hq hb.2).2
    have hmul : (p:ℝ) * depletionPotential 0 (benchmarkDensity p 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpR.le hF
    have he := Real.exp_le_exp.mpr hmul
    simpa [shiftedPrediction] using he
  | succ m ih =>
    have hprev := ih (by omega)
    have hq : 0 < benchmarkDensity p m := by
      have hh := (benchmarkDensity_bounds p m hp (by omega)).1
      linarith
    have he := Real.exp_le_exp.mpr (benchmarkPotential_step p m hp (by omega))
    rw [Real.exp_add, Real.exp_log hq] at he
    rw [shiftedPrediction, Finset.prod_range_succ]
    exact he.trans (mul_le_mul_of_nonneg_right hprev hq.le)

/-- The shifted product is exactly the frozen falling-factorial prediction. -/
theorem randomPrediction_eq_shifted (p k : ℕ) (hp : 0 < p) :
    randomPrediction p k = shiftedPrediction p (2*k-2) := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold randomPrediction shiftedPrediction
  calc
    _ = ∏ i ∈ Finset.range (2*k-2), (((p:ℝ)-2-(i:ℝ))/(p:ℝ)) := by
      rw [Finset.prod_div_distrib]
      simp
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      unfold benchmarkDensity
      field_simp [ne_of_gt hpR] <;> ring

/-- The two bounds on R used for comparing the finite upper estimate to the target. -/
theorem randomPrediction_exp_lower (p k : ℕ) (hp : 0 < p) (hk : 1 ≤ k) (hkp : 4*k ≤ p) :
    Real.exp ((p:ℝ) * depletionPotential 0 (1-2*(k:ℝ)/(p:ℝ))) ≤ randomPrediction p k ∧
    Real.exp (-(p:ℝ)) ≤ randomPrediction p k := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hm : 2*((2*k-2)+2) ≤ p := by omega
  have hn : (2*k-2)+2 = 2*k := by omega
  have hnr : ((2*k-2 : ℕ):ℝ)+2 = 2*(k:ℝ) := by exact_mod_cast hn
  have hq : benchmarkDensity p (2*k-2) = 1-2*(k:ℝ)/(p:ℝ) := by
    unfold benchmarkDensity
    rw [hnr]
  have he := shiftedPrediction_exp_lower p (2*k-2) hp hm
  rw [← randomPrediction_eq_shifted p k hp, hq] at he
  refine ⟨he, ?_⟩
  have hb := benchmarkDensity_bounds p (2*k-2) hp hm
  rw [hq] at hb
  have hF := (depletionPotential_zero_bounds (1-2*(k:ℝ)/(p:ℝ)) (by linarith [hb.1]) hb.2).1
  apply le_trans _ he
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hF hpR.le
  linarith

/-- Any fixed polynomial and constant exponential can be absorbed into exp(τp). -/
theorem polynomial_exp_absorb (d : ℕ) (C τ : ℝ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
      ((p:ℝ)+1)^d * Real.exp C ≤ Real.exp (τ*(p:ℝ)) := by
  let b : ℝ := 2*((d:ℝ)+1)/τ
  have hb : 0 < b := by dsimp [b]; positivity
  have hcoef : (d:ℝ)/b ≤ τ/2 := by
    apply (div_le_iff₀ hb).2
    have he : (τ/2)*b = (d:ℝ)+1 := by
      dsimp [b]
      field_simp [ne_of_gt hτ] <;> ring
    rw [he]
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*((d:ℝ)*Real.log b + τ/2+C)/τ)
  refine ⟨N, ?_⟩
  intro p hp
  have hpR : (N:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hp1 : 0 < (p:ℝ)+1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp1 hb)
  rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hb)] at hlog
  have hlog' : Real.log ((p:ℝ)+1) ≤ Real.log b + ((p:ℝ)+1)/b := by linarith
  have hd : 0 ≤ (d:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left hlog' hd
  have hc := mul_le_mul_of_nonneg_right hcoef hp1.le
  have he : (d:ℝ)*(((p:ℝ)+1)/b) = ((d:ℝ)/b)*((p:ℝ)+1) := by ring
  have hh' : (d:ℝ)*Real.log ((p:ℝ)+1) ≤ (d:ℝ)*Real.log b + (τ/2)*((p:ℝ)+1) := by
    rw [mul_add, he] at hh
    exact hh.trans (add_le_add (le_refl _) hc)
  have hcut : 2*((d:ℝ)*Real.log b + τ/2+C)/τ < (p:ℝ) := lt_of_lt_of_le hN hpR
  have hcut' := (div_lt_iff₀ hτ).mp hcut
  have he' : (d:ℝ)*Real.log ((p:ℝ)+1)+C ≤ τ*(p:ℝ) := by linarith only [hh', hcut']
  have hexp := Real.exp_le_exp.mpr he'
  rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hp1 d)] at hexp
  exact hexp

end
end Nice11
