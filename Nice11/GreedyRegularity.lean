import Nice11.GreedyConcentration

/-! Stage 11: a common Fourier bound in expectation via a finite-tree
Gronwall recursion. No uniform-in-time concentration or new martingale
inequality is required. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 6000000

variable {p : ℕ} [NeZero p]

/-- The largest absolute real coordinate of a nonzero scaled coefficient.
The zero frequency is replaced by zero. -/
def greedyFourierMax (n : ℕ) (s : Root p (n+1)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (ZMod p × Bool)).Nonempty)
    (fun i => if i.1 = 0 then 0 else |complexPart i.2 (scaledFreeCoeff n s i.1)|)

theorem greedyFourierMax_nonneg (n : ℕ) (s : Root p (n+1)) : 0 ≤ greedyFourierMax n s := by
  unfold greedyFourierMax
  have h := Finset.le_sup' (s := (Finset.univ : Finset (ZMod p × Bool)))
    (fun i => if i.1 = 0 then (0:ℝ) else |complexPart i.2 (scaledFreeCoeff n s i.1)|)
    (Finset.mem_univ ((0 : ZMod p), false))
  have hz : ((0 : ZMod p), false).1 = 0 := rfl
  have hzero : (if ((0 : ZMod p), false).1 = 0 then (0 : ℝ)
      else |complexPart false (scaledFreeCoeff n s 0)|) = 0 := if_pos hz
  calc
    (0 : ℝ) = _ := hzero.symm
    _ ≤ _ := h

theorem greedyFourierMax_part (n : ℕ) (s : Root p (n+1)) (i : ZMod p × Bool) (hi : i.1 ≠ 0) :
    |complexPart i.2 (scaledFreeCoeff n s i.1)| ≤ greedyFourierMax n s := by
  unfold greedyFourierMax
  have h := Finset.le_sup' (s := (Finset.univ : Finset (ZMod p × Bool)))
    (fun i => if i.1 = 0 then (0:ℝ) else |complexPart i.2 (scaledFreeCoeff n s i.1)|)
    (Finset.mem_univ i)
  simpa only [if_neg hi] using h

theorem greedyFourierMax_upper (n : ℕ) (s : Root p (n+1)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i : ZMod p × Bool, i.1 ≠ 0 → |complexPart i.2 (scaledFreeCoeff n s i.1)| ≤ B) :
    greedyFourierMax n s ≤ B := by
  unfold greedyFourierMax
  apply Finset.sup'_le
  intro i _
  by_cases hi : i.1 = 0
  · simpa only [if_pos hi] using hB
  · simpa only [if_neg hi] using h i hi

theorem greedyFourierMax_coeff (hp : 0 < p) (n : ℕ) (s : Root p (n+1)) (a : ZMod p) (ha : a ≠ 0) :
    ‖fourierCoeff (occupiedIndicator (freeLabels p s.val (n+1))) a‖ ≤
      2 * greedyFourierMax n s / (p : ℝ) := by
  have h1 := greedyFourierMax_part n s (a,false) ha
  have h2 := greedyFourierMax_part n s (a,true) ha
  have hn := Complex.norm_le_abs_re_add_abs_im (scaledFreeCoeff n s a)
  simp [complexPart] at h1 h2
  have hb : ‖scaledFreeCoeff n s a‖ ≤ 2 * greedyFourierMax n s := by linarith only [h1,h2,hn]
  unfold scaledFreeCoeff at hb
  rw [norm_mul, Complex.norm_natCast] at hb
  apply (le_div_iff₀ (show (0:ℝ) < p by exact_mod_cast hp)).2
  simpa only [mul_comm] using hb

/-- The common drift cost, apart from the first edge's bounded correction. -/
def greedyDriftCost : StepWeight p :=
  fun n s _ => (5000 / (p:ℝ)) * (greedyFourierMax n s + 1)

theorem greedyDriftCost_nonneg (n : ℕ) (s : Root p (n+1)) (t : Fin p) :
    0 ≤ greedyDriftCost n s t := by
  have hm := greedyFourierMax_nonneg n s
  unfold greedyDriftCost
  positivity

theorem greedyDriftCost_bounds (hp : Nat.Prime p) (hp10 : 10 ≤ p) (n : ℕ)
    (s : Root p (n+2)) (t : Fin p) (hv : valid p s.val (n+2))
    (i : ZMod p × Bool) (hi : i.1 ≠ 0) (hdepth : 5*(n+3) ≤ p) :
    |delayedMeanEdge (greedyEdge p) (greedyPartEdge i) (n+1) s t| ≤ greedyDriftCost (n+1) s t := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h10 : (10:ℝ) ≤ p := by exact_mod_cast hp10
  have hd : 5*((n:ℝ)+3) ≤ (p:ℝ) := by exact_mod_cast hdepth
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(3 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by simpa using h
    have hm := nat_mod_eq_of_zmod_eq p 3 0 h'
    rw [Nat.mod_eq_of_lt (show 3 < p by omega), Nat.zero_mod] at hm
    omega
  let M := greedyFourierMax (n+1) s
  let e : ℝ := (2*M+1)/(p:ℝ)
  have hM : 0 ≤ M := greedyFourierMax_nonneg (n+1) s
  have he : 0 < e := by dsimp [e]; positivity
  have hc : ∀ a : ZMod p, a ≠ 0 →
      ‖fourierCoeff (occupiedIndicator (freeLabels p s.val (n+2))) a‖ ≤ e := by
    intro a ha
    apply (greedyFourierMax_coeff hp.pos (n+1) s a ha).trans
    apply div_le_div_of_nonneg_right _ hpR.le
    change 2*M ≤ 2*M+1
    linarith
  have hb := greedyDelayedPart_drift n s t hp (by omega) hv i hi h3 (1/10) e
    (by norm_num) he (by linarith) hc
  apply hb.trans
  change (24*e/(1/10) + 10/(p:ℝ))/(1/10) ≤ (5000/(p:ℝ))*(M+1)
  dsimp [e]
  calc
    _ = (4800*M+2500)/(p:ℝ) := by ring
    _ ≤ (5000*(M+1))/(p:ℝ) := div_le_div_of_nonneg_right (by linarith) hpR.le
    _ = _ := by ring

/-- Pathwise common budget. The first edge may contribute at most two. -/
def greedyDriftBudget (hp : 0 < p) (n : ℕ) (s : Root p (n+1)) : ℝ :=
  additivePath p hp greedyDriftCost n s

theorem greedyDriftBudget_nonneg (hp : 0 < p) (n : ℕ) (s : Root p (n+1)) :
    0 ≤ greedyDriftBudget hp n s := by
  induction n with
  | zero => simp [greedyDriftBudget, additivePath]
  | succ n ih =>
    obtain ⟨⟨r,t⟩,he⟩ := (rootStepEquiv p (n+1) hp (by omega)).surjective s
    change childRoot p (n+1) (by omega) r t = s at he
    subst s
    unfold greedyDriftBudget
    rw [additivePath_child]
    exact add_nonneg (ih r) (greedyDriftCost_nonneg n r t)

theorem greedyDriftPath_bound (hp : Nat.Prime p) (hp10 : 10 ≤ p) (i : ZMod p × Bool) (hi : i.1 ≠ 0)
    (n : ℕ) (s : Root p (n+1)) (hv : valid p s.val (n+1)) (hd : 5*(n+1) ≤ p) :
    additivePath p hp.pos (fun j r t => |delayedMeanEdge (greedyEdge p) (greedyPartEdge i) j r t|) n s ≤
      greedyDriftBudget hp.pos n s + (if n = 0 then 0 else 2) := by
  induction n with
  | zero => simp [additivePath, greedyDriftBudget]
  | succ n ih =>
    obtain ⟨⟨r,t⟩,he⟩ := (rootStepEquiv p (n+1) hp.pos (by omega)).surjective s
    change childRoot p (n+1) (by omega) r t = s at he
    subst s
    have hr := valid_child_prefix p r.val t.val (n+1) hp.pos hv
    have hb := ih r hr (by omega)
    unfold greedyDriftBudget at hb ⊢
    rw [additivePath_child, additivePath_child]
    simp only [Nat.succ_ne_zero, if_false]
    cases n with
    | zero =>
      simp only [additivePath] at *
      have h0 := delayedMeanEdge_abs_bound (greedyEdge p) (greedyPartEdge i) 2 (by norm_num)
        (greedyEdge_nonneg p) (greedyEdge_row_le_one p) (greedyPartEdge_abs i) 0 r t
      have hcost := greedyDriftCost_nonneg 0 r t
      linarith only [h0,hcost]
    | succ j =>
      simp only [Nat.succ_ne_zero, if_false] at hb
      have hcost := greedyDriftCost_bounds hp hp10 j r t hr i hi (by omega)
      linarith only [hb,hcost]

theorem greedyFourierMax_path_bound (hp : Nat.Prime p) (hp10 : 10 ≤ p) (T : ℝ) (hT : 0 < T)
    (n : ℕ) (s : Root p (n+1)) (hv : valid p s.val (n+1)) (hd : 5*(n+1) ≤ p) :
    greedyFourierMax n s ≤ greedyNoiseEnvelope hp.pos T n s + greedyDriftBudget hp.pos n s + 8 := by
  have hN : 0 ≤ greedyNoiseEnvelope hp.pos T n s := by
    unfold greedyNoiseEnvelope fourthFamilyEnvelope
    positivity
  have hB := greedyDriftBudget_nonneg hp.pos n s
  apply greedyFourierMax_upper n s _ (by linarith)
  intro i hi
  have h := greedyFourierPart_bound hp.pos T hT i hi n s hv
  have hb := greedyDriftPath_bound hp hp10 i hi n s hv hd
  have hc : (if n = 0 then (0:ℝ) else 2) ≤ 2 := by split <;> norm_num
  linarith only [h,hb,hc]

/-- On the greedy law, comparison is needed only at valid nodes. -/
theorem greedyTreeMean_mono_valid (hp8 : 8 < p) (n : ℕ) (f g : Root p (n+1) → ℝ)
    (h : ∀ s, valid p s.val (n+1) → f s ≤ g s) :
    treeMean p (by omega) (greedyEdge p) n f ≤ treeMean p (by omega) (greedyEdge p) n g := by
  unfold treeMean
  apply Finset.sum_le_sum
  intro s _
  by_cases hv : valid p s.val (n+1)
  · exact mul_le_mul_of_nonneg_left (h s hv) (pathWeight_nonneg p (by omega) (greedyEdge p) (greedyEdge_nonneg p) n s)
  · rw [greedy_path_zero p hp8 n s hv, zero_mul, zero_mul]

/-- A common estimate for the noise at any depth at most p. -/
theorem greedyNoiseEnvelope_uniform (hp : 2 < p) (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : n ≤ p) :
    treeMean p (by omega) (greedyEdge p) n (greedyNoiseEnvelope (by omega) T n) ≤
      2*T + 4096*(p:ℝ)^3/T^3 := by
  apply (greedyNoiseEnvelope_mean hp T hT n).trans
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have hnR : (n:ℝ) ≤ p := by exact_mod_cast hn
  have hsq : (n:ℝ)^2 ≤ (p:ℝ)^2 := by gcongr
  apply add_le_add (le_refl _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = (4096*(p:ℝ))*(n:ℝ)^2 := by ring
    _ ≤ (4096*(p:ℝ))*(p:ℝ)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- Expected maximum plus one is bounded by the mean budget and a fixed
uniform noise allowance. -/
theorem greedyFourierMax_mean_budget (hp : Nat.Prime p) (hp10 : 10 ≤ p) (T : ℝ) (hT : 0 < T)
    (n : ℕ) (hd : 5*(n+1) ≤ p) :
    treeMean p hp.pos (greedyEdge p) n (fun s => greedyFourierMax n s + 1) ≤
      treeMean p hp.pos (greedyEdge p) n (greedyDriftBudget hp.pos n) + (2*T+4096*(p:ℝ)^3/T^3+9) := by
  calc
    _ ≤ treeMean p hp.pos (greedyEdge p) n
        (fun s => greedyDriftBudget hp.pos n s + greedyNoiseEnvelope hp.pos T n s + 9) := by
      apply greedyTreeMean_mono_valid (by omega)
      intro s hv
      linarith only [greedyFourierMax_path_bound hp hp10 T hT n s hv hd]
    _ = treeMean p hp.pos (greedyEdge p) n (greedyDriftBudget hp.pos n) +
        treeMean p hp.pos (greedyEdge p) n (greedyNoiseEnvelope hp.pos T n) +
        treeMean p hp.pos (greedyEdge p) n (fun _ => 9) := by
      unfold treeMean
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by
      have hN := greedyNoiseEnvelope_uniform (p:=p) (by omega) T hT n (by omega)
      have hC := treeMean_const p (by omega) (greedyEdge p) (greedyEdge_nonneg p) (greedyEdge_row_le_one p) n 9 (by norm_num)
      linarith only [hN,hC]

/-- Mean budget recursion; substochastic rows suffice. -/
theorem greedyDriftBudget_mean_step (hp : 0 < p) (n : ℕ) :
    treeMean p hp (greedyEdge p) (n+1) (greedyDriftBudget hp (n+1)) ≤
      treeMean p hp (greedyEdge p) n (greedyDriftBudget hp n) +
      (5000/(p:ℝ))*treeMean p hp (greedyEdge p) n (fun s => greedyFourierMax n s + 1) := by
  rw [treeMean_step]
  calc
    _ ≤ treeMean p hp (greedyEdge p) n
        (fun r => greedyDriftBudget hp n r + (5000/(p:ℝ))*(greedyFourierMax n r+1)) := by
      apply treeMean_mono p hp (greedyEdge p) (greedyEdge_nonneg p)
      intro r
      have he (t : Fin p) : greedyDriftBudget hp (n+1) (childRoot p (n+1) (by omega) r t) =
          greedyDriftBudget hp n r + (5000/(p:ℝ))*(greedyFourierMax n r+1) := by
        unfold greedyDriftBudget
        simp only [additivePath_child, greedyDriftCost]
      simp only [he, ← Finset.sum_mul]
      have hB := greedyDriftBudget_nonneg hp n r
      have hC := greedyDriftCost_nonneg n r (⟨0,hp⟩ : Fin p)
      change 0 ≤ (5000/(p:ℝ))*(greedyFourierMax n r+1) at hC
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (greedyEdge_row_le_one p n r) (add_nonneg hB hC)
    _ = _ := treeMean_affine p hp (greedyEdge p) n (greedyDriftBudget hp n)
      (fun r => greedyFourierMax n r + 1) (5000/(p:ℝ))

/-- Finite Gronwall bound with an exponential envelope. -/
theorem greedyDriftBudget_gronwall (hp : Nat.Prime p) (hp10 : 10 ≤ p) (T : ℝ) (hT : 0 < T)
    (n : ℕ) (hd : 5*(n+1) ≤ p) :
    let B := 2*T+4096*(p:ℝ)^3/T^3+9
    treeMean p hp.pos (greedyEdge p) n (greedyDriftBudget hp.pos n) + B ≤
      B * Real.exp ((5000/(p:ℝ))*(n:ℝ)) := by
  dsimp only
  let B : ℝ := 2*T+4096*(p:ℝ)^3/T^3+9
  let c : ℝ := 5000/(p:ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change treeMean p hp.pos (greedyEdge p) n (greedyDriftBudget hp.pos n) + B ≤ B*Real.exp (c*(n:ℝ))
  induction n with
  | zero => simp [treeMean, greedyDriftBudget, additivePath]
  | succ n ih =>
    have hprev := ih (by omega)
    have hstep := greedyDriftBudget_mean_step (p:=p) hp.pos n
    have hM := greedyFourierMax_mean_budget hp hp10 T hT n (by omega)
    change treeMean p hp.pos (greedyEdge p) n (fun s => greedyFourierMax n s+1) ≤
      treeMean p hp.pos (greedyEdge p) n (greedyDriftBudget hp.pos n)+B at hM
    change treeMean p hp.pos (greedyEdge p) (n+1) (greedyDriftBudget hp.pos (n+1)) ≤
      treeMean p hp.pos (greedyEdge p) n (greedyDriftBudget hp.pos n) + c*treeMean p hp.pos (greedyEdge p) n (fun s => greedyFourierMax n s+1) at hstep
    have hm := mul_le_mul_of_nonneg_left hM hc
    calc
      _ ≤ (1+c)*(treeMean p hp.pos (greedyEdge p) n (greedyDriftBudget hp.pos n)+B) := by nlinarith only [hstep,hm]
      _ ≤ (1+c)*(B*Real.exp (c*(n:ℝ))) := mul_le_mul_of_nonneg_left hprev (by linarith)
      _ ≤ Real.exp c*(B*Real.exp (c*(n:ℝ))) := mul_le_mul_of_nonneg_right (one_add_le_exponential c) (by positivity)
      _ = _ := by
        rw [show Real.exp c*(B*Real.exp (c*(n:ℝ))) = B*(Real.exp (c*(n:ℝ))*Real.exp c) by ring, ← Real.exp_add]
        push_cast
        rw [show c*(n:ℝ)+c = c*((n:ℝ)+1) by ring]

/-- Explicit uniform expectation bound, valid to depth floor(p/5). -/
theorem greedyFourierMax_mean_bound (hp : Nat.Prime p) (hp10 : 10 ≤ p) (T : ℝ) (hT : 0 < T)
    (n : ℕ) (hd : 5*(n+1) ≤ p) :
    treeMean p hp.pos (greedyEdge p) n (fun s => greedyFourierMax n s + 1) ≤
      (2*T+4096*(p:ℝ)^3/T^3+9)*Real.exp 1000 := by
  have h := greedyDriftBudget_gronwall hp hp10 T hT n hd
  dsimp only at h
  apply (greedyFourierMax_mean_budget hp hp10 T hT n hd).trans (h.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hn : 5*((n:ℝ)+1) ≤ p := by exact_mod_cast hd
  rw [show (5000/(p:ℝ))*(n:ℝ) = (5000*(n:ℝ))/(p:ℝ) by ring]
  exact (div_le_iff₀ hpR).2 (by linarith)

/-- The required o(p) estimate in its epsilon form, uniform in depth.
Choose T = eta*p; the fourth-moment remainder is then a fixed constant. -/
theorem greedyFourierMax_mean_eventual (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ (hp : Nat.Prime p) [NeZero p],
      ∀ n : ℕ, 5*(n+1) ≤ p →
      treeMean p hp.pos (greedyEdge p) n (fun s => greedyFourierMax n s + 1) ≤ ε*(p:ℝ) := by
  let E := Real.exp 1000
  let η := ε/(4*E)
  have hE : 0 < E := Real.exp_pos _
  have hη : 0 < η := by dsimp [η]; positivity
  have hηE : 2*η*E = ε/2 := by dsimp [η]; field_simp [hE.ne'] <;> ring
  let D := (4096/η^3+9)*E
  obtain ⟨N,hN⟩ := exists_nat_gt (D/(ε/2))
  refine ⟨max N 10, ?_⟩
  intro p hpN hp inst n hd
  have hp10 : 10 ≤ p := by omega
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hcut : D/(ε/2) < (p:ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ p by omega))
  have hD : D ≤ (ε/2)*(p:ℝ) := by
    have hc := (div_lt_iff₀ (show 0 < ε/2 by positivity)).1 hcut
    linarith
  have h := greedyFourierMax_mean_bound hp hp10 (η*(p:ℝ)) (by positivity) n hd
  apply h.trans
  have hratio : 4096*(p:ℝ)^3/(η*(p:ℝ))^3 = 4096/η^3 := by
    field_simp [hη.ne',hpR.ne'] <;> ring
  rw [hratio]
  change (2*(η*(p:ℝ))+4096/η^3+9)*E ≤ ε*(p:ℝ)
  calc
    _ = (2*η*E)*(p:ℝ)+D := by dsimp [D]; ring
    _ ≤ _ := by rw [hηE]; linarith only [hD]

end
end Nice11
