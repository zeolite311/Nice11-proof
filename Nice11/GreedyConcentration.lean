import Nice11.GreedyIncrements
import Nice11.DelayedMoments

/-! Stage 10C: delayed centered moments and simultaneous Fourier control
for the actual greedy process. The accumulated drift is kept explicit for
the subsequent expectation recursion. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 5000000

/-- Every greedy row is either a probability row or the zero row. -/
theorem greedyEdge_row_zero_or_one (p : ℕ) (n : ℕ) (r : Root p (n+1)) :
    (∑ t, greedyEdge p n r t) = 0 ∨ (∑ t, greedyEdge p n r t) = 1 := by
  by_cases h : 0 < (successfulDigits p r.val (n+1)).card
  · exact Or.inr (greedyEdge_row_one p n r h)
  · left
    have hz : (successfulDigits p r.val (n+1)).card = 0 := by omega
    have he := Finset.card_eq_zero.mp hz
    simp [greedyEdge, he]

theorem greedyEdge_row_le_one (p : ℕ) (n : ℕ) (r : Root p (n+1)) :
    ∑ t, greedyEdge p n r t ≤ 1 := by
  rcases greedyEdge_row_zero_or_one p n r with h | h <;> rw [h] <;> norm_num

/-- A real coordinate of a complex number, with both coordinates indexed by Bool. -/
def complexPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

theorem complexPart_abs_le (b : Bool) (z : ℂ) : |complexPart b z| ≤ ‖z‖ := by
  cases b
  · simpa [complexPart] using Complex.abs_re_le_norm z
  · simpa [complexPart] using Complex.abs_im_le_norm z

theorem complexPart_sub (b : Bool) (z v : ℂ) :
    complexPart b (z-v) = complexPart b z - complexPart b v := by
  cases b <;> simp [complexPart, Complex.sub_re, Complex.sub_im]

theorem complexPart_weighted_sum {I : Type*} [Fintype I] (b : Bool)
    (w : I → ℝ) (f : I → ℂ) :
    complexPart b (∑ i, (w i : ℂ) * f i) = ∑ i, w i * complexPart b (f i) := by
  cases b <;> simp [complexPart, Complex.re_sum, Complex.im_sum, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

variable {p : ℕ} [NeZero p]

/-- Both real coordinates of every unnormalized Fourier increment. -/
def greedyPartEdge (i : ZMod p × Bool) : StepWeight p :=
  fun n r t => complexPart i.2 (pairCharacter r.val t.val (n+1) i.1)

theorem greedyPartEdge_abs (i : ZMod p × Bool) (n : ℕ) (r : Root p (n+1)) (t : Fin p) :
    |greedyPartEdge i n r t| ≤ 2 :=
  (complexPart_abs_le _ _).trans (pairCharacter_norm r.val t.val (n+1) i.1)

/-- The scaled free-mask coefficient has exactly the unnormalized pair increment. -/
def scaledFreeCoeff (n : ℕ) (r : Root p (n+1)) (a : ZMod p) : ℂ :=
  (p : ℂ) * fourierCoeff (occupiedIndicator (freeLabels p r.val (n+1))) a

theorem scaledFreeCoeff_child (hp : 0 < p) (n : ℕ) (r : Root p (n+1)) (t : Fin p)
    (hv : valid p (childRoot p (n+1) (by omega) r t).val (n+2)) (a : ZMod p) :
    scaledFreeCoeff n r a - scaledFreeCoeff (n+1) (childRoot p (n+1) (by omega) r t) a =
      pairCharacter r.val t.val (n+1) a := by
  have he := freeCoeff_child_exact r.val t.val (n+1) hp hv a
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  unfold scaledFreeCoeff
  change (p : ℂ) * fourierCoeff (occupiedIndicator (freeLabels p r.val (n+1))) a -
    (p : ℂ) * fourierCoeff (occupiedIndicator (freeLabels p (r.val+t.val*p^(n+1)) (n+2))) a = _
  rw [← mul_sub, he, mul_comm, div_mul_cancel₀ _ hpC]

theorem scaledFreeCoeff_initial (hp : 0 < p) (r : Root p 1) (a : ZMod p) (ha : a ≠ 0)
    (hv : valid p r.val 1) : ‖scaledFreeCoeff 0 r a‖ ≤ 2 := by
  have h := freeCoeff_adjacent r.val 0 hv a
  rw [freeCoeff_zero_depth r.val a ha, zero_sub, norm_neg] at h
  unfold scaledFreeCoeff
  rw [norm_mul, Complex.norm_natCast]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  calc
    _ ≤ (p : ℝ) * (2/(p : ℝ)) := mul_le_mul_of_nonneg_left h hpR.le
    _ = 2 := by rw [mul_comm, div_mul_cancel₀ _ hpR.ne']

/-- On valid paths the Fourier sum telescopes to the initial coefficient,
whose norm is at most two. -/
theorem scaledFreePart_path_residual (hp : 0 < p) (i : ZMod p × Bool) (hi : i.1 ≠ 0)
    (n : ℕ) (s : Root p (n+1)) (hv : valid p s.val (n+1)) :
    |complexPart i.2 (scaledFreeCoeff n s i.1) + additivePath p hp (greedyPartEdge i) n s| ≤ 2 := by
  induction n with
  | zero =>
    simp only [additivePath, add_zero]
    exact (complexPart_abs_le _ _).trans (scaledFreeCoeff_initial hp s i.1 hi hv)
  | succ n ih =>
    obtain ⟨⟨r,t⟩, he⟩ := (rootStepEquiv p (n+1) hp (by omega)).surjective s
    change childRoot p (n+1) (by omega) r t = s at he
    subst s
    have hr := valid_child_prefix p r.val t.val (n+1) hp hv
    have h := congrArg (complexPart i.2) (scaledFreeCoeff_child hp n r t hv i.1)
    rw [complexPart_sub] at h
    change _ - _ = greedyPartEdge i n r t at h
    rw [additivePath_child]
    have htel : complexPart i.2 (scaledFreeCoeff (n+1) (childRoot p (n+1) (by omega) r t) i.1) +
        (additivePath p hp (greedyPartEdge i) n r + greedyPartEdge i n r t) =
        complexPart i.2 (scaledFreeCoeff n r i.1) + additivePath p hp (greedyPartEdge i) n r := by
      linarith only [h]
    rw [htel]
    exact ih r hr

/-- The previously audited two-step drift theorem is exactly the delayed
real drift used in the general moment decomposition. -/
theorem greedyDelayedPart_drift (n : ℕ) (r : Root p (n+2)) (t : Fin p)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hv : valid p r.val (n+2))
    (i : ZMod p × Bool) (hi : i.1 ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (γ e : ℝ) (hγ : 0 < γ) (he : 0 < e)
    (hdepth : γ*(p : ℝ) + 4*((n : ℝ)+3) + 1 ≤ (p : ℝ))
    (hcoeff : ∀ b : ZMod p, b ≠ 0 →
      ‖fourierCoeff (occupiedIndicator (freeLabels p r.val (n+2))) b‖ ≤ e) :
    |delayedMeanEdge (greedyEdge p) (greedyPartEdge i) (n+1) r t| ≤
      (24*e/γ + 10/(p : ℝ))/γ := by
  have h := greedyPairTwoStep_drift n r hp hp8 hv i.1 hi h3 γ e hγ he hdepth hcoeff
  calc
    _ = |complexPart i.2 (∑ v : Fin p, (greedyEdge p (n+1) r v : ℂ) *
        (∑ u : Fin p, (greedyEdge p (n+2) (childRoot p (n+2) (by omega) r v) u : ℂ) *
          pairCharacter (childRoot p (n+2) (by omega) r v).val u.val (n+3) i.1))| := by
      simp only [complexPart_weighted_sum, delayedMeanEdge, realRowMean, nextMeanEdge, greedyPartEdge]
    _ ≤ _ := (complexPart_abs_le _ _).trans h

/-- Common pathwise noise envelope for both centered components of all
frequencies and both real coordinates. -/
def greedyNoiseEnvelope (hp : 0 < p) (T : ℝ) (n : ℕ) (s : Root p (n+1)) : ℝ :=
  fourthFamilyEnvelope p hp (fun i : ZMod p × Bool => realRowCentered (greedyEdge p) (greedyPartEdge i)) T n s +
  fourthFamilyEnvelope p hp (fun i : ZMod p × Bool => realRowCentered (greedyEdge p)
    (nextMeanEdge (greedyEdge p) (greedyPartEdge i))) T n s

/-- A simultaneous bound in expectation, at one fixed depth, for all the
centered Fourier fluctuations. The threshold T may depend on p. -/
theorem greedyNoiseEnvelope_mean (hp : 2 < p) (T : ℝ) (hT : 0 < T) (n : ℕ) :
    treeMean p (by omega) (greedyEdge p) n (greedyNoiseEnvelope (by omega) T n) ≤
      2*T + 2*(Fintype.card (ZMod p × Bool) : ℝ)*(1024*(n : ℝ)^2)/T^3 := by
  have hf (i : ZMod p × Bool) := delayedPath_fourth_bounds p hp (greedyEdge p) (greedyPartEdge i)
    2 (by norm_num) (greedyEdge_nonneg p) (greedyEdge_row_zero_or_one p) (greedyPartEdge_abs i) n
  have h1 := fourthFamilyEnvelope_mean p hp (greedyEdge p)
    (fun i : ZMod p × Bool => realRowCentered (greedyEdge p) (greedyPartEdge i)) T
    (1024*(n : ℝ)^2) hT (greedyEdge_nonneg p) (greedyEdge_row_le_one p) n (by
      intro i
      have h := (hf i).1
      convert h using 1 <;> ring)
  have h2 := fourthFamilyEnvelope_mean p hp (greedyEdge p)
    (fun i : ZMod p × Bool => realRowCentered (greedyEdge p) (nextMeanEdge (greedyEdge p) (greedyPartEdge i))) T
    (1024*(n : ℝ)^2) hT (greedyEdge_nonneg p) (greedyEdge_row_le_one p) n (by
      intro i
      have h := (hf i).2
      convert h using 1 <;> ring)
  unfold greedyNoiseEnvelope
  have he := treeMean_affine p (by omega : 0 < p) (greedyEdge p) n
    (fourthFamilyEnvelope p (by omega) (fun i : ZMod p × Bool => realRowCentered (greedyEdge p) (greedyPartEdge i)) T n)
    (fourthFamilyEnvelope p (by omega) (fun i : ZMod p × Bool => realRowCentered (greedyEdge p)
      (nextMeanEdge (greedyEdge p) (greedyPartEdge i))) T n) 1
  simp only [one_mul] at he
  rw [he]
  calc
    _ ≤ (T + (Fintype.card (ZMod p × Bool) : ℝ)*(1024*(n : ℝ)^2)/T^3) +
        (T + (Fintype.card (ZMod p × Bool) : ℝ)*(1024*(n : ℝ)^2)/T^3) := add_le_add h1 h2
    _ = _ := by ring

/-- Every nonzero Fourier coordinate is controlled by a common centered
noise envelope, its accumulated absolute drift, and the constant endpoints. -/
theorem greedyFourierPart_bound (hp : 0 < p) (T : ℝ) (hT : 0 < T)
    (i : ZMod p × Bool) (hi : i.1 ≠ 0) (n : ℕ) (s : Root p (n+1))
    (hv : valid p s.val (n+1)) :
    |complexPart i.2 (scaledFreeCoeff n s i.1)| ≤ greedyNoiseEnvelope hp T n s +
      additivePath p hp (fun j r t => |delayedMeanEdge (greedyEdge p) (greedyPartEdge i) j r t|) n s + 6 := by
  have htel := abs_le.mp (scaledFreePart_path_residual hp i hi n s hv)
  have hraw := delayedPath_abs_bound p hp (greedyEdge p) (greedyPartEdge i) 2 (by norm_num)
    (greedyEdge_nonneg p) (greedyEdge_row_le_one p) (greedyPartEdge_abs i) n s
  have h1 := fourthFamilyEnvelope_point p hp
    (fun i : ZMod p × Bool => realRowCentered (greedyEdge p) (greedyPartEdge i)) T hT n s i
  have h2 := fourthFamilyEnvelope_point p hp
    (fun i : ZMod p × Bool => realRowCentered (greedyEdge p) (nextMeanEdge (greedyEdge p) (greedyPartEdge i))) T hT n s i
  have hA := abs_le.mp (le_refl (|additivePath p hp (greedyPartEdge i) n s|))
  unfold greedyNoiseEnvelope
  rw [abs_le]
  constructor <;> linarith only [htel.1, htel.2, hraw, h1, h2, hA.1, hA.2]

end
end Nice11
