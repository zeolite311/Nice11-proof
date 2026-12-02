import Nice11.TreeMoments

/-! Stage 10C: a two-step conditional drift can be treated with the ordinary
centered tree moments, by splitting the delayed centered increment into two
one-step centered increments. Zero rows are permitted throughout. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 4000000

/-- Conditional mean of a real edge observable. -/
def realRowMean {p : ℕ} (w f : StepWeight p) (n : ℕ) (r : Root p (n+1)) : ℝ :=
  ∑ t, w n r t * f n r t

/-- Ordinary one-step centering. -/
def realRowCentered {p : ℕ} (w f : StepWeight p) : StepWeight p :=
  fun n r t => f n r t - realRowMean w f n r

/-- Next row's mean, viewed as an observable of the present edge. -/
def nextMeanEdge {p : ℕ} (w f : StepWeight p) : StepWeight p :=
  fun n r t => realRowMean w f (n+1) (childRoot p (n+1) (by omega) r t)

/-- Two-step mean of the second increment. -/
def delayedMeanEdge {p : ℕ} (w f : StepWeight p) : StepWeight p :=
  fun n r _ => realRowMean w (nextMeanEdge w f) n r

/-- The absolute value of a weighted mean is bounded by its row mass times
an absolute bound on the observable. -/
theorem realRowMean_mass_bound {p : ℕ} (w f : StepWeight p) (C : ℝ)
    (hw : ∀ n r t, 0 ≤ w n r t) (hf : ∀ n r t, |f n r t| ≤ C)
    (n : ℕ) (r : Root p (n+1)) :
    |realRowMean w f n r| ≤ C * ∑ t, w n r t := by
  unfold realRowMean
  rw [abs_le, Finset.mul_sum]
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro t _
    have h := mul_le_mul_of_nonneg_right (abs_le.mp (hf n r t)).1 (hw n r t)
    calc
      -(C * w n r t) = (-C) * w n r t := by ring
      _ ≤ f n r t * w n r t := h
      _ = w n r t * f n r t := mul_comm _ _
  · apply Finset.sum_le_sum
    intro t _
    have h := mul_le_mul_of_nonneg_right (abs_le.mp (hf n r t)).2 (hw n r t)
    simpa only [mul_comm] using h

theorem realRowMean_abs_bound {p : ℕ} (w f : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) (r : Root p (n+1)) :
    |realRowMean w f n r| ≤ C := by
  calc
    _ ≤ C * ∑ t, w n r t := realRowMean_mass_bound w f C hw hf n r
    _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrow n r) hC

/-- Centering is exact on both probability rows and zero rows. -/
theorem realRowCentered_center {p : ℕ} (w f : StepWeight p) (C : ℝ)
    (hw : ∀ n r t, 0 ≤ w n r t)
    (hrows : ∀ n r, (∑ t, w n r t) = 0 ∨ (∑ t, w n r t) = 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) (r : Root p (n+1)) :
    ∑ t, w n r t * realRowCentered w f n r t = 0 := by
  simp only [realRowCentered, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change realRowMean w f n r - (∑ t, w n r t) * realRowMean w f n r = 0
  rcases hrows n r with h | h
  · have hb := realRowMean_mass_bound w f C hw hf n r
    rw [h, mul_zero] at hb
    have hz : realRowMean w f n r = 0 := by
      have hh := abs_le.mp hb
      linarith
    rw [hz]
    ring
  · rw [h, one_mul, sub_self]

theorem realRowCentered_abs_bound {p : ℕ} (w f : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) (r : Root p (n+1)) (t : Fin p) :
    |realRowCentered w f n r t| ≤ 2*C := by
  have hm := realRowMean_abs_bound w f C hC hw hrow hf n r
  have ht := hf n r t
  unfold realRowCentered
  rw [abs_le]
  have h1 := abs_le.mp hm
  have h2 := abs_le.mp ht
  constructor <;> linarith

theorem nextMeanEdge_abs_bound {p : ℕ} (w f : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) (r : Root p (n+1)) (t : Fin p) :
    |nextMeanEdge w f n r t| ≤ C :=
  realRowMean_abs_bound w f C hC hw hrow hf _ _

theorem delayedMeanEdge_abs_bound {p : ℕ} (w f : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) (r : Root p (n+1)) (t : Fin p) :
    |delayedMeanEdge w f n r t| ≤ C :=
  realRowMean_abs_bound w (nextMeanEdge w f) C hC hw hrow
    (nextMeanEdge_abs_bound w f C hC hw hrow hf) n r

/-- The boundary correction telescopes exactly, even on killed paths. -/
theorem delayedPath_residual_child (p : ℕ) (hp : 0 < p) (w f : StepWeight p)
    (n : ℕ) (r : Root p (n+1)) (t : Fin p) :
    let s := childRoot p (n+1) (by omega) r t
    additivePath p hp f (n+1) s + realRowMean w f (n+1) s -
      additivePath p hp (realRowCentered w f) (n+1) s -
      additivePath p hp (realRowCentered w (nextMeanEdge w f)) (n+1) s -
      additivePath p hp (delayedMeanEdge w f) (n+1) s =
    additivePath p hp f n r + realRowMean w f n r -
      additivePath p hp (realRowCentered w f) n r -
      additivePath p hp (realRowCentered w (nextMeanEdge w f)) n r -
      additivePath p hp (delayedMeanEdge w f) n r := by
  dsimp only
  simp only [additivePath_child, realRowCentered, nextMeanEdge, delayedMeanEdge]
  ring

theorem delayedPath_residual_bound (p : ℕ) (hp : 0 < p) (w f : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) (s : Root p (n+1)) :
    |additivePath p hp f n s + realRowMean w f n s -
      additivePath p hp (realRowCentered w f) n s -
      additivePath p hp (realRowCentered w (nextMeanEdge w f)) n s -
      additivePath p hp (delayedMeanEdge w f) n s| ≤ C := by
  induction n with
  | zero =>
    simpa only [additivePath, zero_add, sub_zero] using realRowMean_abs_bound w f C hC hw hrow hf 0 s
  | succ n ih =>
    obtain ⟨⟨r,t⟩, he⟩ := (rootStepEquiv p (n+1) hp (by omega)).surjective s
    change childRoot p (n+1) (by omega) r t = s at he
    subst s
    rw [delayedPath_residual_child p hp w f n r t]
    exact ih r

/-- The absolute value of a cumulative observable is at most the cumulative
absolute values of its increments. -/
theorem additivePath_abs_le (p : ℕ) (hp : 0 < p) (f : StepWeight p)
    (n : ℕ) (s : Root p (n+1)) :
    |additivePath p hp f n s| ≤ additivePath p hp (fun j r t => |f j r t|) n s := by
  induction n with
  | zero => simp [additivePath]
  | succ n ih =>
    obtain ⟨⟨r,t⟩, he⟩ := (rootStepEquiv p (n+1) hp (by omega)).surjective s
    change childRoot p (n+1) (by omega) r t = s at he
    subst s
    simp only [additivePath_child]
    calc
      _ ≤ |additivePath p hp f n r| + |f n r t| := abs_add_le _ _
      _ ≤ _ := add_le_add (ih r) (le_refl _)

/-- The original path sum is controlled by two ordinary centered paths,
the accumulated delayed drift, and a bounded endpoint correction. -/
theorem delayedPath_abs_bound (p : ℕ) (hp : 0 < p) (w f : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) (s : Root p (n+1)) :
    |additivePath p hp f n s| ≤
      |additivePath p hp (realRowCentered w f) n s| +
      |additivePath p hp (realRowCentered w (nextMeanEdge w f)) n s| +
      additivePath p hp (fun j r t => |delayedMeanEdge w f j r t|) n s + 2*C := by
  have h := abs_le.mp (delayedPath_residual_bound p hp w f C hC hw hrow hf n s)
  have hm := abs_le.mp (realRowMean_abs_bound w f C hC hw hrow hf n s)
  have hd := additivePath_abs_le p hp (delayedMeanEdge w f) n s
  have hD := abs_le.mp (le_refl (|additivePath p hp (realRowCentered w f) n s|))
  have hQ := abs_le.mp (le_refl (|additivePath p hp (realRowCentered w (nextMeanEdge w f)) n s|))
  have hB := abs_le.mp (le_refl (|additivePath p hp (delayedMeanEdge w f) n s|))
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hm.1,hm.2,hd,hD.1,hD.2,hQ.1,hQ.2,hB.1,hB.2]

/-- Both centered components satisfy the already verified fourth-moment bound. -/
theorem delayedPath_fourth_bounds (p : ℕ) (hp : 2 < p) (w f : StepWeight p) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n r t, 0 ≤ w n r t)
    (hrows : ∀ n r, (∑ t, w n r t) = 0 ∨ (∑ t, w n r t) = 1)
    (hf : ∀ n r t, |f n r t| ≤ C) (n : ℕ) :
    treeMean p (by omega) w n (fun s => additivePath p (by omega) (realRowCentered w f) n s ^ 4) ≤
      4*(n : ℝ)^2*(2*C)^4 ∧
    treeMean p (by omega) w n (fun s => additivePath p (by omega)
      (realRowCentered w (nextMeanEdge w f)) n s ^ 4) ≤ 4*(n : ℝ)^2*(2*C)^4 := by
  have hrow : ∀ n r, ∑ t, w n r t ≤ 1 := by
    intro j r
    rcases hrows j r with h | h <;> rw [h] <;> norm_num
  have hc : 0 ≤ 2*C := by positivity
  constructor
  · exact centered_tree_fourth p hp w (realRowCentered w f) (2*C) hc hw hrow
      (realRowCentered_center w f C hw hrows hf) (realRowCentered_abs_bound w f C hC hw hrow hf) n
  · have hg := nextMeanEdge_abs_bound w f C hC hw hrow hf
    exact centered_tree_fourth p hp w (realRowCentered w (nextMeanEdge w f)) (2*C) hc hw hrow
      (realRowCentered_center w (nextMeanEdge w f) C hw hrows hg)
      (realRowCentered_abs_bound w (nextMeanEdge w f) C hC hw hrow hg) n

/-- Expectations commute with finite sums of observables. -/
theorem treeMean_family_sum {I : Type*} [Fintype I] (p : ℕ) (hp : 0 < p)
    (w : StepWeight p) (n : ℕ) (F : I → Root p (n+1) → ℝ) :
    treeMean p hp w n (fun s => ∑ i, F i s) = ∑ i, treeMean p hp w n (F i) := by
  unfold treeMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A deterministic envelope for every member of a finite family of path
sums. No union over times is needed for the subsequent expectation recursion. -/
def fourthFamilyEnvelope {I : Type*} [Fintype I] (p : ℕ) (hp : 0 < p)
    (d : I → StepWeight p) (T : ℝ) (n : ℕ) (s : Root p (n+1)) : ℝ :=
  T + (∑ i, additivePath p hp (d i) n s ^ 4) / T^3

theorem fourthFamilyEnvelope_point {I : Type*} [Fintype I] (p : ℕ) (hp : 0 < p)
    (d : I → StepWeight p) (T : ℝ) (hT : 0 < T) (n : ℕ) (s : Root p (n+1)) (i : I) :
    |additivePath p hp (d i) n s| ≤ fourthFamilyEnvelope p hp d T n s := by
  unfold fourthFamilyEnvelope
  have hsum : additivePath p hp (d i) n s ^ 4 ≤ ∑ j, additivePath p hp (d j) n s ^ 4 :=
    Finset.single_le_sum (f := fun j : I => additivePath p hp (d j) n s ^ 4)
      (fun j _ => by positivity) (Finset.mem_univ i)
  exact (abs_le_threshold_fourth _ T hT).trans
    (add_le_add (le_refl T) (div_le_div_of_nonneg_right hsum (by positivity)))

theorem fourthFamilyEnvelope_mean {I : Type*} [Fintype I] (p : ℕ) (hp : 2 < p)
    (w : StepWeight p) (d : I → StepWeight p) (T B : ℝ) (hT : 0 < T)
    (hw : ∀ n r t, 0 ≤ w n r t) (hrow : ∀ n r, ∑ t, w n r t ≤ 1)
    (n : ℕ) (hfourth : ∀ i, treeMean p (by omega) w n
      (fun s => additivePath p (by omega) (d i) n s ^ 4) ≤ B) :
    treeMean p (by omega) w n (fourthFamilyEnvelope p (by omega) d T n) ≤
      T + (Fintype.card I : ℝ)*B / T^3 := by
  have hsum : (∑ i : I, treeMean p (by omega) w n
      (fun s => additivePath p (by omega) (d i) n s ^ 4)) ≤ (Fintype.card I : ℝ)*B := by
    calc
      _ ≤ ∑ _i : I, B := Finset.sum_le_sum (fun i _ => hfourth i)
      _ = _ := by simp [nsmul_eq_mul]
  have hconst := treeMean_const p hp w hw hrow n T hT.le
  calc
    _ = treeMean p (by omega) w n (fun _ => T) + (1/T^3) *
        treeMean p (by omega) w n (fun s => ∑ i, additivePath p (by omega) (d i) n s ^ 4) := by
      have he : fourthFamilyEnvelope p (by omega) d T n =
          (fun s => T + (1/T^3) * ∑ i, additivePath p (by omega) (d i) n s ^ 4) := by
        funext s
        unfold fourthFamilyEnvelope
        ring
      rw [he, treeMean_affine]
    _ ≤ _ := by
      rw [treeMean_family_sum]
      have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1/T^3 by positivity)
      have he : (1/T^3) * ((Fintype.card I : ℝ)*B) = (Fintype.card I : ℝ)*B/T^3 := by ring
      rw [he] at hm
      linarith only [hconst, hm]

end
end Nice11
