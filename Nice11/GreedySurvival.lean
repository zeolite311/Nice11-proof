import Nice11.GreedyRegularity

/-! Stage 12: expected one-sided survival deficit, path comparison, and
finite Jensen. All probabilities refer to the frozen root sample space. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 6000000

variable {p : ℕ} [NeZero p]

/-- Independent-digit success fraction for extension number n. -/
def benchmarkRow (p n : ℕ) : ℝ :=
  benchmarkDensity p (2*n) * benchmarkDensity p (2*n+1)

/-- Actual success fraction of a row, independent of the digit selected. -/
def greedySurvivalRate (n : ℕ) (r : Root p (n+1)) : ℝ :=
  ((successfulDigits p r.val (n+1)).card : ℝ) / (p:ℝ)

/-- Only downward errors matter for the lower bound. -/
def survivalDeficit (n : ℕ) (r : Root p (n+1)) : ℝ :=
  max 0 (benchmarkRow p n - greedySurvivalRate n r)

def survivalDeficitPath (hp : 0 < p) (n : ℕ) (r : Root p (n+1)) : ℝ :=
  additivePath p hp (fun j s _ => survivalDeficit j s) n r

theorem benchmarkRow_bounds (hp : 0 < p) (n : ℕ) (hd : 5*(n+2) ≤ p) :
    0 < benchmarkRow p n ∧ benchmarkRow p n ≤ 1 := by
  have h1 := benchmarkDensity_bounds p (2*n) hp (by omega)
  have h2 := benchmarkDensity_bounds p (2*n+1) hp (by omega)
  unfold benchmarkRow
  constructor
  · exact mul_pos (by linarith [h1.1]) (by linarith [h2.1])
  · calc
      _ ≤ (1:ℝ)*1 := mul_le_mul h1.2 h2.2 (by linarith [h2.1]) (by norm_num)
      _ = 1 := by norm_num

theorem benchmarkRow_step (hp : 0 < p) (n : ℕ) :
    randomPrediction p (n+2) = randomPrediction p (n+1) * benchmarkRow p n := by
  simp only [randomPrediction_eq_shifted p _ hp]
  have h1 : 2*(n+2)-2 = (2*n+1)+1 := by omega
  have h2 : 2*(n+1)-2 = 2*n := by omega
  rw [h1,h2]
  unfold shiftedPrediction benchmarkRow
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  ring

theorem greedySurvivalRate_nonneg (n : ℕ) (r : Root p (n+1)) :
    0 ≤ greedySurvivalRate n r := by
  unfold greedySurvivalRate
  positivity

theorem greedySurvivalRate_lower (hp : Nat.Prime p) (hp10 : 10 ≤ p) (n : ℕ)
    (r : Root p (n+1)) (hv : valid p r.val (n+1)) (hd : 5*(n+1) ≤ p) :
    (1:ℝ)/10 ≤ greedySurvivalRate n r := by
  have hR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h10 : (10:ℝ) ≤ p := by exact_mod_cast hp10
  have hdepth : 5*((n:ℝ)+1) ≤ (p:ℝ) := by exact_mod_cast hd
  have hr := ((mem_admissible_iff p (n+1) r.val).1 r.property).2
  have hc := successfulDigits_fraction r.val (n+1) hp (by omega) (by omega) hr hv (1/10)
    (by push_cast; linarith)
  unfold greedySurvivalRate
  exact (le_div_iff₀ hR).2 hc

theorem survivalDeficit_nonneg (n : ℕ) (r : Root p (n+1)) : 0 ≤ survivalDeficit n r :=
  le_max_left _ _

theorem survivalDeficit_le_one (hp : 0 < p) (n : ℕ) (r : Root p (n+1))
    (hd : 5*(n+2) ≤ p) : survivalDeficit n r ≤ 1 := by
  have hb := (benchmarkRow_bounds hp n hd).2
  have hx := greedySurvivalRate_nonneg n r
  unfold survivalDeficit
  exact max_le (by norm_num) (by linarith)

theorem freeDensity_valid (hp : 0 < p) (r j : ℕ) (hv : valid p r j) :
    occupiedDensity (freeLabels p r j) = 1-2*(j:ℝ)/(p:ℝ) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (usedLabels p r j))
  rw [usedLabels_card p r j hp hv] at hs
  have hu : (Finset.univ : Finset (ZMod p)).card = p := by simp
  rw [hu] at hs
  have he : ((freeLabels p r j).card : ℝ) + 2*(j:ℝ) = (p:ℝ) := by
    unfold freeLabels
    exact_mod_cast hs
  unfold occupiedDensity
  apply (div_eq_iff hpR.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hpR.ne']
  linarith

/-- Both independent-label factors at the next depth are bounded above
by the old free-label density. -/
theorem benchmarkRow_le_old_square (hp : 0 < p) (n : ℕ) (r : Root p (n+1))
    (hv : valid p r.val (n+1)) (hd : 5*(n+3) ≤ p) :
    benchmarkRow p (n+1) ≤ occupiedDensity (freeLabels p r.val (n+1))^2 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have h1 := benchmarkDensity_bounds p (2*(n+1)) hp (by omega)
  have h2 := benchmarkDensity_bounds p (2*(n+1)+1) hp (by omega)
  have hq := (occupiedDensity_bounds (freeLabels p r.val (n+1))).1
  have he := freeDensity_valid hp r.val (n+1) hv
  have hle1 : benchmarkDensity p (2*(n+1)) ≤ occupiedDensity (freeLabels p r.val (n+1)) := by
    rw [he]
    unfold benchmarkDensity
    push_cast
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by linarith) hpR.le
  have hle2 : benchmarkDensity p (2*(n+1)+1) ≤ occupiedDensity (freeLabels p r.val (n+1)) := by
    rw [he]
    unfold benchmarkDensity
    push_cast
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by linarith) hpR.le
  unfold benchmarkRow
  rw [pow_two]
  exact mul_le_mul hle1 hle2 (by linarith [h2.1]) hq

/-- The old centered overlap controls the next row's one-sided deficit.
The two removed labels cost at most 4/p and the excluded diagonal 1/p. -/
theorem survivalDeficit_child_bound (hp : Nat.Prime p) (hp10 : 10 ≤ p) (n : ℕ)
    (r : Root p (n+1)) (t : Fin p) (ht : t ∈ successfulDigits p r.val (n+1))
    (hd : 5*(n+3) ≤ p) :
    survivalDeficit (n+1) (childRoot p (n+1) (by omega) r t) ≤
      ‖affineCorrelation 3 (occupiedIndicator (freeLabels p r.val (n+1)))
          (occupiedIndicator (freeLabels p r.val (n+1)))
          (offset p (r.val+t.val*p^(n+1)) (n+2)) -
        (occupiedDensity (freeLabels p r.val (n+1)) : ℂ)^2‖ + 5/(p:ℝ) := by
  let s := childRoot p (n+1) (by omega) r t
  have hs : valid p s.val (n+2) := (mem_successfulDigits p r.val (n+1) t).1 ht
  have hr := valid_child_prefix p r.val t.val (n+1) hp.pos hs
  let c := offset p s.val (n+2)
  let f := occupiedIndicator (freeLabels p r.val (n+1))
  let g := occupiedIndicator (freeLabels p s.val (n+2))
  let q := occupiedDensity (freeLabels p r.val (n+1))
  let x := greedySurvivalRate (n+1) s
  let A := affineCorrelation 3 f f c
  let B := affineCorrelation 3 g g c
  have hA : ‖A-B‖ ≤ 4/(p:ℝ) := by
    have h := affine_autocorrelation_l1 hp (by omega) f g 1 (by norm_num)
      (occupiedIndicator_norm_le _) (occupiedIndicator_norm_le _) c
    have hfg := freeIndicator_adjacent s.val (n+1) hs
    change (∑ z : ZMod p, ‖occupiedIndicator (freeLabels p (r.val+t.val*p^(n+1)) (n+1)) z - g z‖) = 2 at hfg
    rw [freeIndicator_child_prefix r.val t.val (n+1)] at hfg
    change (∑ z : ZMod p, ‖f z-g z‖) = 2 at hfg
    rw [hfg] at h
    convert h using 1 <;> ring
  have hs2 := ((mem_admissible_iff p (n+2) s.val).1 s.property).2
  have hcard := successful_card_eq p s.val (n+2) hp (by omega) (by omega) hs2 hs
  have hB : ‖(x:ℂ)-B‖ ≤ 1/(p:ℝ) := by
    have h := successfulLabel_density_error (usedLabels p s.val (n+2)) c hp (by omega)
    rw [← hcard] at h
    change ‖((greedySurvivalRate (n+1) s:ℝ):ℂ)-B‖ ≤ _
    unfold B g freeLabels
    simp only [greedySurvivalRate, Complex.ofReal_div, Complex.ofReal_natCast]
    exact h
  have hnorm : ‖((q:ℂ)^2)-(x:ℂ)‖ ≤ ‖A-(q:ℂ)^2‖ + 5/(p:ℝ) := by
    calc
      _ = ‖((q:ℂ)^2-A)+(A-B)+(B-(x:ℂ))‖ := by congr 1; ring
      _ ≤ ‖(q:ℂ)^2-A‖+‖A-B‖+‖B-(x:ℂ)‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ _ := by
        have hB' : ‖B-(x:ℂ)‖ ≤ 1/(p:ℝ) := by rw [norm_sub_rev]; exact hB
        have hA' : ‖(q:ℂ)^2-A‖ = ‖A-(q:ℂ)^2‖ := by rw [norm_sub_rev]
        rw [hA']
        calc
          _ ≤ ‖A-(q:ℂ)^2‖ + 4/(p:ℝ) + 1/(p:ℝ) :=
            add_le_add (add_le_add (le_refl _) hA) hB'
          _ = _ := by ring
  have hreal : |q^2-x| ≤ ‖A-(q:ℂ)^2‖+5/(p:ℝ) := by
    have he : ((q:ℂ)^2)-(x:ℂ) = ((q^2-x:ℝ):ℂ) := by push_cast <;> rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hb := benchmarkRow_le_old_square hp.pos n r hr hd
  change max 0 (benchmarkRow p (n+1)-x) ≤ ‖A-(q:ℂ)^2‖+5/(p:ℝ)
  apply max_le
  · positivity
  · exact (sub_le_sub_right hb x).trans ((le_abs_self _).trans hreal)

/-- Real row averaging, including the case of an empty row. -/
theorem greedyRealRow_eq (n : ℕ) (r : Root p (n+1)) (f : Fin p → ℝ) :
    (∑ t, greedyEdge p n r t * f t) =
      (∑ t ∈ successfulDigits p r.val (n+1), f t) /
        ((successfulDigits p r.val (n+1)).card:ℝ) := by
  let A := successfulDigits p r.val (n+1)
  calc
    _ = ∑ t : Fin p, if t ∈ A then f t / (A.card:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ∈ A
      · have ht' : t ∈ successfulDigits p r.val (n+1) := ht
        simp [greedyEdge, A, ht', div_eq_mul_inv, mul_comm]
      · have ht' : t ∉ successfulDigits p r.val (n+1) := ht
        simp [greedyEdge, ht, ht']
    _ = _ := by
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter (fun t : Fin p => t ∈ A)) = A := by ext t; simp
      rw [hfilter, Finset.sum_div]

/-- From depth two onward, the mean deficit at a child is controlled
by the Fourier regularity at its parent. -/
theorem survivalDeficit_child_mean (hp : Nat.Prime p) (hp10 : 10 ≤ p) (n : ℕ)
    (r : Root p (n+2)) (hv : valid p r.val (n+2)) (hd : 5*(n+4) ≤ p) :
    (∑ t, greedyEdge p (n+1) r t * survivalDeficit (n+2)
      (childRoot p (n+2) (by omega) r t)) ≤
      (250/(p:ℝ))*(greedyFourierMax (n+1) r+1) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h10 : (10:ℝ) ≤ p := by exact_mod_cast hp10
  have hdR : 5*((n:ℝ)+4) ≤ (p:ℝ) := by exact_mod_cast hd
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(3 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by simpa using h
    have hm := nat_mod_eq_of_zmod_eq p 3 0 h'
    rw [Nat.mod_eq_of_lt (show 3 < p by omega), Nat.zero_mod] at hm
    omega
  let M := greedyFourierMax (n+1) r
  let e : ℝ := (2*M+1)/(p:ℝ)
  let A := successfulDigits p r.val (n+2)
  let g : Fin p → ℝ := fun t => ‖affineCorrelation 3 (occupiedIndicator (freeLabels p r.val (n+2)))
        (occupiedIndicator (freeLabels p r.val (n+2))) (offset p (r.val+t.val*p^(n+2)) (n+3)) -
        (occupiedDensity (freeLabels p r.val (n+2)) : ℂ)^2‖
  have hM : 0 ≤ M := greedyFourierMax_nonneg (n+1) r
  have he : 0 < e := by dsimp [e]; positivity
  have hc : ∀ a : ZMod p, a ≠ 0 → ‖fourierCoeff (occupiedIndicator (freeLabels p r.val (n+2))) a‖ ≤ e := by
    intro a ha
    apply (greedyFourierMax_coeff hp.pos (n+1) r a ha).trans
    apply div_le_div_of_nonneg_right _ hpR.le
    change 2*M ≤ 2*M+1
    linarith
  have hr := ((mem_admissible_iff p (n+2) r.val).1 r.property).2
  have hcard : (1:ℝ)/10*(p:ℝ) ≤ (A.card:ℝ) :=
    successfulDigits_fraction r.val (n+2) hp (by omega) (by omega) hr hv (1/10)
      (by push_cast; linarith)
  have hA : 0 < (A.card:ℝ) := (mul_pos (by norm_num : (0:ℝ)<1/10) hpR).trans_le hcard
  have hg : (∑ t ∈ A, g t)/(A.card:ℝ) ≤ 12*e/(1/10) :=
    successfulOffset_overlap_mean r.val n hp (by omega) hr hv h3 (1/10) e (by norm_num) he hcard hc
  rw [greedyRealRow_eq]
  change (∑ t ∈ A, survivalDeficit (n+2) (childRoot p (n+2) (by omega) r t))/(A.card:ℝ) ≤ _
  have hpt : ∀ t ∈ A, survivalDeficit (n+2) (childRoot p (n+2) (by omega) r t) ≤ g t+5/(p:ℝ) := by
    intro t ht
    exact survivalDeficit_child_bound hp hp10 (n+1) r t ht (by omega)
  calc
    _ ≤ (∑ t ∈ A, (g t+5/(p:ℝ)))/(A.card:ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hA.le
    _ = (∑ t ∈ A, g t)/(A.card:ℝ)+5/(p:ℝ) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [hA.ne'] <;> ring
    _ ≤ 12*e/(1/10)+5/(p:ℝ) := add_le_add hg (le_refl _)
    _ = (240*M+125)/(p:ℝ) := by dsimp [e]; ring
    _ ≤ _ := by
      change (240*M+125)/(p:ℝ) ≤ (250/(p:ℝ))*(M+1)
      calc
        _ ≤ (250*(M+1))/(p:ℝ) := div_le_div_of_nonneg_right (by linarith) hpR.le
        _ = _ := by ring

/-- The mean row deficit is uniformly small after the first two rows. -/
theorem survivalDeficit_mean_bound (hp : Nat.Prime p) (hp10 : 10 ≤ p) (n : ℕ)
    (hd : 5*(n+4) ≤ p) :
    treeMean p hp.pos (greedyEdge p) (n+2) (survivalDeficit (n+2)) ≤
      (250/(p:ℝ))*treeMean p hp.pos (greedyEdge p) (n+1)
        (fun r => greedyFourierMax (n+1) r+1) := by
  rw [treeMean_step]
  calc
    _ ≤ treeMean p hp.pos (greedyEdge p) (n+1)
        (fun r => (250/(p:ℝ))*(greedyFourierMax (n+1) r+1)) := by
      apply greedyTreeMean_mono_valid (by omega)
      intro r hv
      exact survivalDeficit_child_mean hp hp10 n r hv hd
    _ = _ := by
      unfold treeMean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring

end
end Nice11
