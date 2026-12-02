import Nice11.GreedySurvival

/-! Stage 12 continued: turn expected deficits into the exponential lower
bound, via an elementary finite Jensen argument. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 6000000

variable {p : ℕ} [NeZero p]

theorem survivalDeficitPath_nonneg (hp : 0 < p) (n : ℕ) (s : Root p (n+1)) :
    0 ≤ survivalDeficitPath hp n s := by
  induction n with
  | zero => simp [survivalDeficitPath, additivePath]
  | succ n ih =>
    obtain ⟨⟨r,t⟩,he⟩ := (rootStepEquiv p (n+1) hp (by omega)).surjective s
    change childRoot p (n+1) (by omega) r t = s at he
    subst s
    unfold survivalDeficitPath
    rw [additivePath_child]
    exact add_nonneg (ih r) (survivalDeficit_nonneg n r)

theorem survivalDeficitPath_mean_step (hp : 0 < p) (n : ℕ) :
    treeMean p hp (greedyEdge p) (n+1) (survivalDeficitPath hp (n+1)) ≤
      treeMean p hp (greedyEdge p) n (survivalDeficitPath hp n) +
        treeMean p hp (greedyEdge p) n (survivalDeficit n) := by
  rw [treeMean_step]
  calc
    _ ≤ treeMean p hp (greedyEdge p) n (fun r => survivalDeficitPath hp n r + survivalDeficit n r) := by
      apply treeMean_mono p hp (greedyEdge p) (greedyEdge_nonneg p)
      intro r
      have he (t : Fin p) : survivalDeficitPath hp (n+1) (childRoot p (n+1) (by omega) r t) =
          survivalDeficitPath hp n r + survivalDeficit n r := by
        unfold survivalDeficitPath
        rw [additivePath_child]
      simp only [he, ← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (greedyEdge_row_le_one p n r)
        (add_nonneg (survivalDeficitPath_nonneg hp n r) (survivalDeficit_nonneg n r))
    _ = _ := by
      unfold treeMean
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring

theorem survivalDeficit_mean_le_one (hp : 2 < p) (n : ℕ) (hd : 5*(n+2) ≤ p) :
    treeMean p (by omega) (greedyEdge p) n (survivalDeficit n) ≤ 1 := by
  calc
    _ ≤ treeMean p (by omega) (greedyEdge p) n (fun _ => 1) := by
      apply treeMean_mono p (by omega) (greedyEdge p) (greedyEdge_nonneg p)
      intro r
      exact survivalDeficit_le_one (by omega) n r hd
    _ ≤ _ := treeMean_const p hp (greedyEdge p) (greedyEdge_nonneg p) (greedyEdge_row_le_one p) n 1 (by norm_num)

/-- Fixed-depth Fourier regularity gives a uniform small average deficit
for every row after the first two. -/
theorem survivalDeficit_mean_eventual (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ (hp : Nat.Prime p) [NeZero p],
      ∀ n : ℕ, 5*(n+4) ≤ p →
        treeMean p hp.pos (greedyEdge p) (n+2) (survivalDeficit (n+2)) ≤ η := by
  obtain ⟨N,hN⟩ := greedyFourierMax_mean_eventual (η/250) (by positivity)
  refine ⟨max N 10, ?_⟩
  intro p hpN hp inst n hd
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h := hN p (by omega) hp (n+1) (by omega)
  calc
    _ ≤ (250/(p:ℝ))*treeMean p hp.pos (greedyEdge p) (n+1)
        (fun r => greedyFourierMax (n+1) r+1) := survivalDeficit_mean_bound hp (by omega) n hd
    _ ≤ (250/(p:ℝ))*(η/250*(p:ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = η := by field_simp [hpR.ne'] <;> ring

/-- Sum of row deficits: the initial two rows are charged at most one each. -/
theorem survivalDeficitPath_mean_bound (hp : Nat.Prime p) (hp10 : 10 ≤ p) (η : ℝ) (hη : 0 ≤ η)
    (n : ℕ) (hd : 5*(n+1) ≤ p)
    (hrow : ∀ j : ℕ, 5*(j+4) ≤ p →
      treeMean p hp.pos (greedyEdge p) (j+2) (survivalDeficit (j+2)) ≤ η) :
    treeMean p hp.pos (greedyEdge p) n (survivalDeficitPath hp.pos n) ≤
      ((min n 2 : ℕ):ℝ)+η*(n:ℝ) := by
  induction n with
  | zero => simp [treeMean, survivalDeficitPath, additivePath]
  | succ n ih =>
    have hprev := ih (by omega)
    have hstep := survivalDeficitPath_mean_step hp.pos n
    cases n with
    | zero =>
      have h0 := survivalDeficit_mean_le_one (p:=p) (by omega) 0 (by omega)
      norm_num at hprev ⊢
      linarith only [hprev,hstep,h0,hη]
    | succ n =>
      cases n with
      | zero =>
        have h1 := survivalDeficit_mean_le_one (p:=p) (by omega) 1 (by omega)
        norm_num at hprev ⊢
        linarith only [hprev,hstep,h1,hη]
      | succ j =>
        have h := hrow j (by omega)
        have hm : min (j+1+1) 2 = 2 := Nat.min_eq_right (by omega)
        have hm' : min (j+1+1+1) 2 = 2 := Nat.min_eq_right (by omega)
        change treeMean p hp.pos (greedyEdge p) (j+2) (survivalDeficitPath hp.pos (j+2)) ≤
          ((min (j+1+1) 2 : ℕ):ℝ)+η*((j+1+1:ℕ):ℝ) at hprev
        change treeMean p hp.pos (greedyEdge p) (j+3) (survivalDeficitPath hp.pos (j+3)) ≤
          ((min (j+1+1+1) 2 : ℕ):ℝ)+η*((j+1+1+1:ℕ):ℝ)
        rw [hm] at hprev
        rw [hm']
        push_cast at hprev ⊢
        linarith only [hprev,hstep,h]

/-- A downward additive deficit gives a multiplicative exponential bound
when the true success fraction is bounded away from zero. -/
theorem exp_deficit_lower (x y : ℝ) (hx : (1:ℝ)/10 ≤ x) (hy : 0 < y) :
    y * Real.exp (-10*max 0 (y-x)) ≤ x := by
  have hx0 : 0 < x := by linarith
  let d := max 0 (y-x)
  have hd : 0 ≤ d := le_max_left _ _
  have hdx : y-x ≤ (10*d)*x := by
    have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ 10*d by positivity)
    exact (le_max_right 0 (y-x)).trans (by linarith only [hm])
  have hratio : (y-x)/x ≤ 10*d := (div_le_iff₀ hx0).2 hdx
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx0)
  rw [Real.log_div hy.ne' hx0.ne'] at hlog
  have he : y/x-1 = (y-x)/x := by field_simp [hx0.ne'] <;> ring
  rw [he] at hlog
  have hh : Real.log y + (-10*d) ≤ Real.log x := by linarith only [hratio,hlog]
  have h := Real.exp_le_exp.mpr hh
  rw [Real.exp_add, Real.exp_log hy, Real.exp_log hx0] at h
  exact h

/-- Pointwise likelihood lower bound along every valid path. -/
theorem survivalFactor_path_lower (hp : Nat.Prime p) (hp10 : 10 ≤ p) (n : ℕ)
    (s : Root p (n+1)) (hv : valid p s.val (n+1)) (hd : 5*(n+1) ≤ p) :
    randomPrediction p (n+1)*Real.exp (-10*survivalDeficitPath hp.pos n s) ≤
      pathWeight p hp.pos (survivalFactor p) n s := by
  induction n with
  | zero => simp [survivalDeficitPath, additivePath, pathWeight, randomPrediction]
  | succ n ih =>
    obtain ⟨⟨r,t⟩,he⟩ := (rootStepEquiv p (n+1) hp.pos (by omega)).surjective s
    change childRoot p (n+1) (by omega) r t = s at he
    subst s
    have hr := valid_child_prefix p r.val t.val (n+1) hp.pos hv
    have hprev := ih r hr (by omega)
    have hx := greedySurvivalRate_lower hp hp10 n r hr (by omega)
    have hy := (benchmarkRow_bounds hp.pos n hd).1
    have hrow := exp_deficit_lower (greedySurvivalRate n r) (benchmarkRow p n) hx hy
    change benchmarkRow p n * Real.exp (-10*survivalDeficit n r) ≤ greedySurvivalRate n r at hrow
    rw [pathWeight_child, benchmarkRow_step hp.pos n]
    have he : survivalDeficitPath hp.pos (n+1) (childRoot p (n+1) (by omega) r t) =
        survivalDeficitPath hp.pos n r + survivalDeficit n r := by
      unfold survivalDeficitPath
      rw [additivePath_child]
    rw [he]
    have hsplit : -10*(survivalDeficitPath hp.pos n r + survivalDeficit n r) =
        -10*survivalDeficitPath hp.pos n r + (-10*survivalDeficit n r) := by ring
    rw [hsplit, Real.exp_add]
    calc
      _ = (randomPrediction p (n+1)*Real.exp (-10*survivalDeficitPath hp.pos n r))*
          (benchmarkRow p n*Real.exp (-10*survivalDeficit n r)) := by ring
      _ ≤ pathWeight p hp.pos (survivalFactor p) n r * greedySurvivalRate n r :=
        mul_le_mul hprev hrow (mul_nonneg hy.le (Real.exp_pos _).le)
          (pathWeight_nonneg p hp.pos (survivalFactor p) (fun j s u => by unfold survivalFactor; positivity) n r)
      _ = _ := rfl

/-- Finite Jensen for exp, proved using its elementary supporting line. -/
theorem finite_exp_jensen {I : Type*} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1) :
    Real.exp (∑ i, w i*x i) ≤ ∑ i, w i*Real.exp (x i) := by
  let m := ∑ i, w i*x i
  have hpt (i : I) : Real.exp m * (1+x i-m) ≤ Real.exp (x i) := by
    calc
      _ = Real.exp m * (1+(x i-m)) := by ring
      _ ≤ Real.exp m * Real.exp (x i-m) :=
        mul_le_mul_of_nonneg_left (one_add_le_exponential (x i-m)) (Real.exp_pos m).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsum : (∑ i, w i*(1+x i-m)) = 1 := by
    calc
      _ = ∑ i, (w i + w i*x i - w i*m) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, w i)+(∑ i, w i*x i)-(∑ i, w i)*m := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = 1 := by rw [hmass]; change 1+m-1*m = 1; ring
  change Real.exp m ≤ _
  calc
    _ = Real.exp m * (∑ i, w i*(1+x i-m)) := by rw [hsum,mul_one]
    _ = ∑ i, w i*(Real.exp m*(1+x i-m)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw i))

/-- Average the path comparison and apply Jensen under the exact greedy law. -/
theorem probability_lower_by_deficit (hp : Nat.Prime p) (hp10 : 10 ≤ p) (n : ℕ)
    (hd : 5*(n+1) ≤ p) :
    randomPrediction p (n+1)*Real.exp (-10*treeMean p hp.pos (greedyEdge p) n
      (survivalDeficitPath hp.pos n)) ≤ probability p (n+1) := by
  let w := pathWeight p hp.pos (greedyEdge p) n
  let D := survivalDeficitPath hp.pos n
  let R := randomPrediction p (n+1)
  have hw : ∀ s, 0 ≤ w s := pathWeight_nonneg p hp.pos (greedyEdge p) (greedyEdge_nonneg p) n
  have hmass : ∑ s, w s = 1 := greedy_path_total p hp (by omega) n (by omega)
  have hR : 0 < R := (Real.exp_pos (-(p:ℝ))).trans_le
    (randomPrediction_exp_lower p (n+1) hp.pos (by omega) (by omega)).2
  have hj := finite_exp_jensen w (fun s => -10*D s) hw hmass
  have he : (∑ s, w s*(-10*D s)) = -10*treeMean p hp.pos (greedyEdge p) n D := by
    unfold treeMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change w s*(-10*D s) = -10*(w s*D s)
    ring
  rw [he] at hj
  rw [probability_eq_greedy_weighted_sum p (by omega) n]
  change R*Real.exp (-10*treeMean p hp.pos (greedyEdge p) n D) ≤ _
  calc
    _ ≤ R*(∑ s, w s*Real.exp (-10*D s)) := mul_le_mul_of_nonneg_left hj hR.le
    _ = ∑ s, w s*(R*Real.exp (-10*D s)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hv : valid p s.val (n+1)
      · exact mul_le_mul_of_nonneg_left (survivalFactor_path_lower hp hp10 n s hv hd) (hw s)
      · have hz : w s = 0 := greedy_path_zero p (by omega) n s hv
        change w s*(R*Real.exp (-10*D s)) ≤ w s*pathWeight p hp.pos (survivalFactor p) n s
        rw [hz,zero_mul,zero_mul]

/-- Lower inequality at every depth at most p/5, with positivity. -/
theorem lower_probability_eventual (τ : ℝ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p → ∀ k : ℕ, 1 ≤ k → 5*k ≤ p →
      0 < probability p k ∧ 0 < randomPrediction p k ∧
        randomPrediction p k * Real.exp (-τ*(p:ℝ)) ≤ probability p k := by
  let η := τ/20
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := survivalDeficit_mean_eventual η hη
  obtain ⟨L,hL⟩ := exists_nat_gt (40/τ)
  refine ⟨max (max N L) 10, ?_⟩
  intro p hpN hp k hk hd
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp10 : 10 ≤ p := by omega
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hcut : (40:ℝ)/τ < (p:ℝ) := hL.trans_le (by exact_mod_cast (show L ≤ p by omega))
  have hbig : (40:ℝ) ≤ τ*(p:ℝ) := by
    have hh := (div_lt_iff₀ hτ).1 hcut
    linarith only [hh]
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = n+1 := ⟨k-1,by omega⟩
  have hmean := survivalDeficitPath_mean_bound hp hp10 η hη.le n hd (hN p (by omega) hp)
  have hmin : ((min n 2 : ℕ):ℝ) ≤ 2 := by exact_mod_cast min_le_right n 2
  have hn : (n:ℝ) ≤ p := by exact_mod_cast (show n ≤ p by omega)
  have hsmall := mul_le_mul_of_nonneg_left hn hη.le
  have hcost : 10*treeMean p hp.pos (greedyEdge p) n (survivalDeficitPath hp.pos n) ≤ τ*(p:ℝ) := by
    dsimp [η] at hmean hsmall
    linarith only [hmean,hmin,hsmall,hbig]
  have hR : 0 < randomPrediction p (n+1) := (Real.exp_pos (-(p:ℝ))).trans_le
    (randomPrediction_exp_lower p (n+1) hp.pos (by omega) (by omega)).2
  have hlo : randomPrediction p (n+1)*Real.exp (-τ*(p:ℝ)) ≤ probability p (n+1) := by
    calc
      _ ≤ randomPrediction p (n+1)*Real.exp (-10*treeMean p hp.pos (greedyEdge p) n
          (survivalDeficitPath hp.pos n)) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith only [hcost])) hR.le
      _ ≤ _ := probability_lower_by_deficit hp hp10 n hd
  exact ⟨(mul_pos hR (Real.exp_pos _)).trans_le hlo,hR,hlo⟩

/-- Lower half of the frozen conjecture, including both positivity claims. -/
theorem conjecture11_lower (τ : ℝ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p → p % 20 = 13 →
      0 < probability p (p/5) ∧ 0 < randomPrediction p (p/5) ∧
        randomPrediction p (p/5)*Real.exp (-τ*(p:ℝ)) ≤ probability p (p/5) := by
  obtain ⟨N,hN⟩ := lower_probability_eventual τ hτ
  refine ⟨max N 5, ?_⟩
  intro p hp hpprime _
  exact hN p (by omega) hpprime (p/5) (by omega) (by omega)

end
end Nice11
