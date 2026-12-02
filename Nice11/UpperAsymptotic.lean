import Nice11.BenchmarkBounds

/-! Stage 9C2: upper exponential sandwich, with explicit parameter ordering. -/
open scoped BigOperators
namespace Nice11
noncomputable section
set_option maxHeartbeats 5000000

/-- Elementary exponential power identity, avoiding version-dependent names. -/
theorem exp_nat_power (a : ℝ) (n : ℕ) : Real.exp a ^ n = Real.exp (a * (n:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

/-- A bound used for both normalizers and the binary exceptional-path factor. -/
theorem one_add_le_exponential (a : ℝ) : 1+a ≤ Real.exp a := by
  have hh := Real.log_le_sub_one_of_pos (Real.exp_pos a)
  rw [Real.log_exp] at hh
  linarith

/-- The exceptional contribution can be made exponentially smaller than R. -/
theorem upper_exceptional_exp (p n h : ℕ) (b : ℝ) (hb : 0 < b)
    (hn : n ≤ p) (hh : b*(p:ℝ) ≤ (h:ℝ)) :
    (2:ℝ)^n * (Real.exp (-3/b))^h ≤ Real.exp (-2*(p:ℝ)) := by
  have hnR : (n:ℝ) ≤ (p:ℝ) := by exact_mod_cast hn
  have htwo : (2:ℝ) ≤ Real.exp 1 := by
    have he := one_add_le_exponential 1
    linarith
  have hpow : (2:ℝ)^n ≤ (Real.exp 1)^n := by
    apply pow_le_pow_left₀ <;> linarith
  rw [exp_nat_power, one_mul] at hpow
  have hc : (p:ℝ) ≤ (h:ℝ)/b := by
    apply (le_div_iff₀ hb).2
    simpa [mul_comm] using hh
  calc
    _ ≤ Real.exp (n:ℝ) * (Real.exp (-3/b))^h :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = Real.exp ((n:ℝ) + (-3/b)*(h:ℝ)) := by rw [exp_nat_power, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have he : (-3/b)*(h:ℝ) = -3*((h:ℝ)/b) := by ring
      rw [he]
      linarith

/-- Regular contribution relative to the original random benchmark. -/
theorem upper_regular_exp (p n h K : ℕ) (δ a ell b τ : ℝ)
    (hp : 0 < p) (hkp : 4*(n+1) ≤ p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 0 < τ)
    (ha : 0 < a) (hell : 0 ≤ ell)
    (hd : 2*δ ≤ τ/8) (hl : ell ≤ τ/8) (hab : a*b ≤ τ/8)
    (hh : (h:ℝ) ≤ b*(p:ℝ)+1) :
    regularPathFactor p n h K δ (Real.exp a) (Real.exp ell) ≤
      randomPrediction p (n+1) * Real.exp (τ/2*(p:ℝ)) *
        Real.exp ((K:ℝ)*(2*(Real.log (1+δ)-Real.log δ))+3*a) := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hnR : (n:ℝ) ≤ (p:ℝ) := by exact_mod_cast (show n ≤ p by omega)
  have hkR : (4:ℝ)*((n+1:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast hkp
  let q : ℝ := 1-2*((n+1:ℕ):ℝ)/(p:ℝ)
  have hq : (1:ℝ)/2 ≤ q := by
    have hdv : 2*((n+1:ℕ):ℝ)/(p:ℝ) ≤ (1:ℝ)/2 := by
      apply (div_le_iff₀ hpR).2
      linarith
    dsimp [q]
    linarith
  have hF := depletionPotential_regularization δ q hδ hδ1 hq
  have hFr := mul_le_mul_of_nonneg_left hF hpR.le
  have hdp := mul_le_mul_of_nonneg_right hd hpR.le
  have hlp := mul_le_mul_of_nonneg_right hl hpR.le
  have hln := mul_le_mul_of_nonneg_left hnR hell
  have hbp := mul_le_mul_of_nonneg_right hab hpR.le
  have hah := mul_le_mul_of_nonneg_left hh ha.le
  have hExp :
      (p:ℝ)*depletionPotential δ q + (K:ℝ)*(2*(Real.log (1+δ)-Real.log δ)) +
        (a*2 + ell*(n:ℝ) + a*(h:ℝ)) ≤
      (p:ℝ)*depletionPotential 0 q + τ/2*(p:ℝ) +
        ((K:ℝ)*(2*(Real.log (1+δ)-Real.log δ))+3*a) := by
    nlinarith only [hFr, hdp, hlp, hln, hbp, hah, mul_nonneg hτ.le hpR.le]
  have hR := (randomPrediction_exp_lower p (n+1) hp (by omega) hkp).1
  change Real.exp ((p:ℝ)*depletionPotential 0 q) ≤ randomPrediction p (n+1) at hR
  unfold regularPathFactor
  change Real.exp ((p:ℝ)*depletionPotential δ q + (K:ℝ)*(2*(Real.log (1+δ)-Real.log δ))) *
    (Real.exp a ^ 2 * Real.exp ell ^ n * Real.exp a ^ h) ≤ _
  rw [exp_nat_power a 2, exp_nat_power ell n, exp_nat_power a h]
  simp only [show ((2:ℕ):ℝ) = 2 by norm_num]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply (Real.exp_le_exp.mpr hExp).trans
  rw [Real.exp_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le) (Real.exp_pos _).le

/-- The upper half of Conjecture 11, in fact for every depth 1 ≤ k ≤ p/4. -/
theorem upper_probability_eventual (τ : ℝ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p → ∀ k : ℕ,
      1 ≤ k → 4*k ≤ p →
      probability p k ≤ randomPrediction p k * Real.exp (τ*(p:ℝ)) := by
  let δ : ℝ := min 1 (τ/16)
  let η : ℝ := τ/16
  let ell : ℝ := τ/8
  have hτ16 : 0 < τ / 16 := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) hτ16
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hd : 2*δ ≤ τ/8 := by
    have hh : δ ≤ τ/16 := min_le_right _ _
    linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hell : 0 < ell := by dsimp [ell]; positivity
  let a : ℝ := 1/δ^2
  have ha : 0 < a := by dsimp [a]; positivity
  let b : ℝ := τ/(8*a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a*b = τ/8 := by
    dsimp [b]
    field_simp [ne_of_gt ha] <;> ring
  let ν : ℝ := Real.exp (-3/b)
  have hν : 0 < ν := Real.exp_pos _
  have hν1 : ν ≤ 1 := by
    have he := Real.exp_le_exp.mpr (show -3/b ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le)
    simpa only [ν, Real.exp_zero] using he
  let ε : ℝ := δ*η*ν/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbound : 4*(ε^2/(δ^2*η^2)) ≤ ν := by
    have he : 4*(ε^2/(δ^2*η^2)) = ν^2/4 := by
      dsimp [ε]
      field_simp [ne_of_gt hδ, ne_of_gt hη] <;> ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_right hν1 hν.le
    nlinarith only [hh, hν.le]
  have hA : 1 ≤ Real.exp a := by linarith [one_add_le_exponential a]
  have hA' : 1/δ^2 ≤ Real.exp a := by
    change a ≤ Real.exp a
    linarith [one_add_le_exponential a]
  have hL : 1 ≤ Real.exp ell := by linarith [one_add_le_exponential ell]
  obtain ⟨d,K,N₀,hfinite⟩ := uniform_upper_probability δ ε hδ hε
  let C : ℝ := (K:ℝ)*(2*(Real.log (1+δ)-Real.log δ))+3*a
  have hC : 0 ≤ C := by
    have hlog := Real.log_le_log hδ (show δ ≤ 1+δ by linarith)
    have hh : 0 ≤ (K:ℝ)*(2*(Real.log (1+δ)-Real.log δ)) :=
      mul_nonneg (by positivity) (by linarith)
    dsimp [C]
    linarith
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt ((4*(2/δ+1/δ^2)/δ)/η)
  obtain ⟨N₂,hN₂⟩ := polynomial_exp_absorb d (C+Real.log 2) (τ/2) (by positivity)
  refine ⟨max 9 (max N₀ (max N₁ N₂)), ?_⟩
  intro p hpN hp k hk hkp
  have hp8 : 8 < p := by omega
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hN0 : N₀ ≤ p := by omega
  have hN1 : N₁ ≤ p := by omega
  have hN2 : N₂ ≤ p := by omega
  have hcut : (4*(2/δ+1/δ^2)/δ)/η < (p:ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast hN1)
  have hcorr : (4*(2/δ+1/δ^2)/δ)/(p:ℝ) ≤ η := by
    apply (div_le_iff₀ hp0).2
    have hh := (div_lt_iff₀ hη).1 hcut
    linarith
  have hL' : 1+η+(4*(2/δ+1/δ^2)/δ)/(p:ℝ) ≤ Real.exp ell := by
    have he : ell = 2*η := by dsimp [ell, η]; ring
    linarith [one_add_le_exponential ell]
  let n : ℕ := k-1
  have hn : n+1 = k := by dsimp [n]; omega
  let h : ℕ := ⌈b*(p:ℝ)⌉₊
  have hhlo : b*(p:ℝ) ≤ (h:ℝ) := Nat.le_ceil _
  have hhhi : (h:ℝ) ≤ b*(p:ℝ)+1 := (Nat.ceil_lt_add_one (mul_nonneg hb.le hp0.le)).le
  have hf := hfinite p hp hp8 hN0 η ν (Real.exp a) (Real.exp ell) n h
    (by omega) hη hν hν1 hbound hA hA' hL hL'
  have hr := upper_regular_exp p n h K δ a ell b τ hp.pos (by omega) hδ hδ1 hτ ha hell.le hd
    (le_refl _) hab.le hhhi
  change regularPathFactor p n h K δ (Real.exp a) (Real.exp ell) ≤
    randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ))*Real.exp C at hr
  have hbmk := (randomPrediction_exp_lower p (n+1) hp.pos (by omega) (by omega)).2
  have hR : 0 ≤ randomPrediction p (n+1) := (Real.exp_pos _).le.trans hbmk
  have ht := upper_exceptional_exp p n h b hb (by omega) hhlo
  change (2:ℝ)^n*ν^h ≤ Real.exp (-2*(p:ℝ)) at ht
  have htR : (2:ℝ)^n*ν^h ≤ randomPrediction p (n+1) :=
    ht.trans ((Real.exp_le_exp.mpr (by linarith : -2*(p:ℝ) ≤ -(p:ℝ))).trans hbmk)
  have hE : 1 ≤ Real.exp (τ/2*(p:ℝ)) := by
    have he := Real.exp_le_exp.mpr (show 0 ≤ τ/2*(p:ℝ) by positivity)
    simpa only [Real.exp_zero] using he
  have hEC : 1 ≤ Real.exp C := by
    have he := Real.exp_le_exp.mpr hC
    simpa only [Real.exp_zero] using he
  have ht' : (2:ℝ)^n*ν^h ≤ randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ))*Real.exp C := by
    apply htR.trans
    calc
      _ = randomPrediction p (n+1)*1 := by ring
      _ ≤ randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ)) := mul_le_mul_of_nonneg_left hE hR
      _ = randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ))*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEC (by positivity)
  have habs := hN₂ p hN2
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)] at habs
  rw [← hn]
  calc
    _ ≤ ((p:ℝ)+1)^d * (regularPathFactor p n h K δ (Real.exp a) (Real.exp ell)+(2:ℝ)^n*ν^h) := hf
    _ ≤ ((p:ℝ)+1)^d *
        (randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ))*Real.exp C +
         randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ))*Real.exp C) :=
      mul_le_mul_of_nonneg_left (add_le_add hr ht') (by positivity)
    _ = (randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ))) *
        (((p:ℝ)+1)^d*(Real.exp C*2)) := by ring
    _ ≤ (randomPrediction p (n+1)*Real.exp (τ/2*(p:ℝ))) * Real.exp (τ/2*(p:ℝ)) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      have he : τ/2*(p:ℝ)+τ/2*(p:ℝ) = τ*(p:ℝ) := by ring
      rw [he]

/-- Upper inequality for the exact depth and prime class in the frozen target. -/
theorem conjecture11_upper (τ : ℝ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p → p % 20 = 13 →
      probability p (p/5) ≤ randomPrediction p (p/5)*Real.exp (τ*(p:ℝ)) := by
  obtain ⟨N,hN⟩ := upper_probability_eventual τ hτ
  refine ⟨max N 5, ?_⟩
  intro p hp hprime _
  exact hN p (by omega) hprime (p/5) (by omega) (by omega)

end
end Nice11
