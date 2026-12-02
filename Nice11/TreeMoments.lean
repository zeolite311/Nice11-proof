import Nice11.UpperAsymptotic
import Nice11.GreedyFourier

/-! Stage 10A: finite centered-increment fourth moments. Substochastic
rows suffice, so zero rows on invalid prefixes cause no problem. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 3000000

/-- Sum of real increments along a root path. -/
def additivePath (p : ℕ) (hp : 0 < p) (d : StepWeight p) :
    (n : ℕ) → Root p (n + 1) → ℝ
  | 0, _ => 0
  | n + 1, s => additivePath p hp d n (parentRoot p (n + 1) hp (by omega) s) +
      d n (parentRoot p (n + 1) hp (by omega) s) (lastRootDigit p (n + 1) hp s)

theorem additivePath_child (p : ℕ) (hp : 0 < p) (d : StepWeight p) (n : ℕ)
    (r : Root p (n + 1)) (t : Fin p) :
    additivePath p hp d (n + 1) (childRoot p (n + 1) (by omega) r t) =
      additivePath p hp d n r + d n r t := by
  have he := (rootStepEquiv p (n + 1) hp (by omega)).left_inv (r, t)
  have hr : parentRoot p (n + 1) hp (by omega)
      (childRoot p (n + 1) (by omega) r t) = r :=
    congrArg (fun x : Root p (n + 1) × Fin p => x.1) he
  have ht : lastRootDigit p (n + 1) hp (childRoot p (n + 1) (by omega) r t) = t :=
    congrArg (fun x : Root p (n + 1) × Fin p => x.2) he
  simp only [additivePath, hr, ht]

/-- Expectation with respect to a finite, possibly killed, tree law. -/
def treeMean (p : ℕ) (hp : 0 < p) (w : StepWeight p) (n : ℕ)
    (f : Root p (n + 1) → ℝ) : ℝ :=
  ∑ r, pathWeight p hp w n r * f r

theorem treeMean_step (p : ℕ) (hp : 0 < p) (w : StepWeight p) (n : ℕ)
    (f : Root p (n + 2) → ℝ) :
    treeMean p hp w (n + 1) f =
      treeMean p hp w n (fun r => ∑ t, w n r t * f (childRoot p (n + 1) (by omega) r t)) := by
  unfold treeMean
  rw [sum_root_children p (n + 1) hp (by omega)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [pathWeight_child]
  ring

theorem treeMean_mono (p : ℕ) (hp : 0 < p) (w : StepWeight p)
    (hw : ∀ n r t, 0 ≤ w n r t) (n : ℕ) (f g : Root p (n + 1) → ℝ)
    (hfg : ∀ r, f r ≤ g r) : treeMean p hp w n f ≤ treeMean p hp w n g := by
  unfold treeMean
  apply Finset.sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_left (hfg r) (pathWeight_nonneg p hp w hw n r)

theorem treeMean_const (p : ℕ) (hp : 2 < p) (w : StepWeight p)
    (hw : ∀ n r t, 0 ≤ w n r t) (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    treeMean p (by omega) w n (fun _ => c) ≤ c := by
  unfold treeMean
  rw [← Finset.sum_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (pathWeight_total_le_one p hp w hw hrow n) hc

theorem treeMean_affine (p : ℕ) (hp : 0 < p) (w : StepWeight p) (n : ℕ)
    (f g : Root p (n + 1) → ℝ) (a : ℝ) :
    treeMean p hp w n (fun r => f r + a * g r) =
      treeMean p hp w n f + a * treeMean p hp w n g := by
  unfold treeMean
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Pointwise quadratic bound for a bounded increment. -/
theorem bounded_increment_sq (x y C : ℝ) (hC : 0 ≤ C) (hy : |y| ≤ C) :
    (x + y)^2 ≤ x^2 + C^2 + 2*x*y := by
  have h := abs_le.mp hy
  have hs : y^2 ≤ C^2 := by nlinarith [mul_nonneg (show 0 ≤ C-y by linarith) (show 0 ≤ C+y by linarith)]
  nlinarith

/-- Fourth-power bound retaining just the centered linear term. -/
theorem bounded_increment_fourth (x y C : ℝ) (hC : 0 ≤ C) (hy : |y| ≤ C) :
    (x + y)^4 ≤ x^4 + 8*C^2*x^2 + 3*C^4 + 4*x^3*y := by
  have h := abs_le.mp hy
  have hs : y^2 ≤ C^2 := by nlinarith [mul_nonneg (show 0 ≤ C-y by linarith) (show 0 ≤ C+y by linarith)]
  have h4 : y^4 ≤ C^4 := by
    nlinarith [mul_le_mul hs hs (sq_nonneg y) (sq_nonneg C)]
  have h2 := mul_le_mul_of_nonneg_right hs (sq_nonneg x)
  nlinarith [sq_nonneg (x*y-y^2)]

/-- A centered row eliminates its linear term. -/
theorem centered_row_bound {T : Type*} [Fintype T] (w d : T → ℝ)
    (B c : ℝ) (f : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hrow : ∑ t, w t ≤ 1) (hcenter : ∑ t, w t * d t = 0)
    (hB : 0 ≤ B) (hf : ∀ t, f t ≤ B + c*d t) :
    ∑ t, w t * f t ≤ B := by
  calc
    _ ≤ ∑ t, (w t * B + c * (w t * d t)) := by
      apply Finset.sum_le_sum
      intro t _
      calc
        _ ≤ w t * (B+c*d t) := mul_le_mul_of_nonneg_left (hf t) (hw t)
        _ = _ := by ring
    _ = (∑ t, w t) * B := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hcenter, mul_zero, add_zero]
    _ ≤ B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hrow hB

/-- Second moment grows at most linearly with the number of extensions. -/
theorem centered_tree_second (p : ℕ) (hp : 2 < p) (w d : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hcenter : ∀ n r, ∑ t, w n r t * d n r t = 0)
    (hd : ∀ n r t, |d n r t| ≤ C) (n : ℕ) :
    treeMean p (by omega) w n (fun r => additivePath p (by omega) d n r ^ 2) ≤ (n : ℝ)*C^2 := by
  induction n with
  | zero => simp [treeMean, additivePath]
  | succ n ih =>
    rw [treeMean_step]
    calc
      _ ≤ treeMean p (by omega) w n
          (fun r => additivePath p (by omega) d n r ^ 2 + C^2) := by
        apply treeMean_mono p (by omega) w hw
        intro r
        simp only [additivePath_child]
        apply centered_row_bound (w n r) (d n r) _ (2*additivePath p (by omega) d n r)
        · exact hw n r
        · exact hrow n r
        · exact hcenter n r
        · positivity
        · intro t
          simpa only [mul_assoc] using bounded_increment_sq (additivePath p (by omega) d n r) (d n r t) C hC (hd n r t)
      _ = treeMean p (by omega) w n (fun r => additivePath p (by omega) d n r ^ 2) +
          1 * treeMean p (by omega) w n (fun _ => C^2) := by
        simpa only [one_mul] using treeMean_affine p (by omega) w n
          (fun r => additivePath p (by omega) d n r ^ 2) (fun _ => C^2) 1
      _ ≤ _ := by
        have hc := treeMean_const p hp w hw hrow n (C^2) (sq_nonneg C)
        push_cast
        linarith

/-- Fourth moment grows quadratically, uniformly over every finite tree law. -/
theorem centered_tree_fourth (p : ℕ) (hp : 2 < p) (w d : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hcenter : ∀ n r, ∑ t, w n r t * d n r t = 0)
    (hd : ∀ n r t, |d n r t| ≤ C) (n : ℕ) :
    treeMean p (by omega) w n (fun r => additivePath p (by omega) d n r ^ 4) ≤ 4*(n : ℝ)^2*C^4 := by
  induction n with
  | zero => simp [treeMean, additivePath]
  | succ n ih =>
    rw [treeMean_step]
    calc
      _ ≤ treeMean p (by omega) w n
          (fun r => (additivePath p (by omega) d n r ^ 4 + 8*C^2*additivePath p (by omega) d n r ^ 2) + 3*C^4) := by
        apply treeMean_mono p (by omega) w hw
        intro r
        simp only [additivePath_child]
        apply centered_row_bound (w n r) (d n r) _ (4*additivePath p (by omega) d n r ^ 3)
        · exact hw n r
        · exact hrow n r
        · exact hcenter n r
        · positivity
        · intro t
          exact bounded_increment_fourth (additivePath p (by omega) d n r) (d n r t) C hC (hd n r t)
      _ = treeMean p (by omega) w n (fun r => additivePath p (by omega) d n r ^ 4) +
          8*C^2 * treeMean p (by omega) w n (fun r => additivePath p (by omega) d n r ^ 2) +
          treeMean p (by omega) w n (fun _ => 3*C^4) := by
        have h := treeMean_affine p (by omega) w n
          (fun r => additivePath p (by omega) d n r ^ 4 + 8*C^2*additivePath p (by omega) d n r ^ 2)
          (fun _ => 3*C^4) 1
        simp only [one_mul] at h
        rw [h, treeMean_affine]
      _ ≤ _ := by
        have h2 := centered_tree_second p hp w d C hC hw hrow hcenter hd n
        have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8*C^2 by positivity)
        have h4 := treeMean_const p hp w hw hrow n (3*C^4) (by positivity)
        push_cast
        nlinarith [show 0 ≤ C^4 by positivity]

/-- Threshold trick: the fourth moment controls an absolute first moment
without a fractional-power inequality. -/
theorem abs_le_threshold_fourth (x T : ℝ) (hT : 0 < T) :
    |x| ≤ T + x^4 / T^3 := by
  by_cases h : |x| ≤ T
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hx : T ≤ |x| := le_of_lt (lt_of_not_ge h)
    have h3 : T^3 ≤ |x|^3 := by
      gcongr
    have hm := mul_le_mul_of_nonneg_left h3 (abs_nonneg x)
    have h4 : |x|^4 = x^4 := by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
    have hh : |x| ≤ x^4 / T^3 := by
      apply (le_div_iff₀ (by positivity : 0 < T^3)).2
      calc
        _ ≤ |x| * |x|^3 := hm
        _ = x^4 := by rw [← pow_succ', h4]
    linarith

end
end Nice11
