import Nice11.PathDepletion

/-! Stage 7A: finite exponential-moment and exceptional-event bounds. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 3000000

/-- Unrestricted root digit sampling, without killing invalid paths. -/
def uniformEdge (p : ℕ) : StepWeight p := fun _ _ _ => 1 / (p : ℝ)

theorem uniformEdge_nonneg (p : ℕ) (n : ℕ) (r : Root p (n + 1)) (t : Fin p) :
    0 ≤ uniformEdge p n r t := by
  unfold uniformEdge
  positivity

theorem uniformEdge_row (p : ℕ) (hp : 0 < p) (n : ℕ) (r : Root p (n + 1)) :
    (∑ t : Fin p, uniformEdge p n r t) = 1 := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [uniformEdge, nsmul_eq_mul, div_eq_mul_inv, hpR]

theorem uniform_path_exact (p : ℕ) (hp : 0 < p) (n : ℕ) (r : Root p (n + 1)) :
    pathWeight p hp (uniformEdge p) n r = 1 / (p : ℝ) ^ n := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
      rw [pathWeight, ih]
      simp only [uniformEdge, pow_succ, div_mul_div_comm, one_mul]

/-- General total-mass bound for rows whose sums are bounded by L. -/
theorem pathWeight_total_le_pow (p : ℕ) (hp : 2 < p) (w : StepWeight p) (L : ℝ)
    (hw : ∀ n r t, 0 ≤ w n r t) (hrow : ∀ n r, (∑ t : Fin p, w n r t) ≤ L)
    (hL : 0 ≤ L) (n : ℕ) :
    (∑ r : Root p (n + 1), pathWeight p (by omega) w n r) ≤ L ^ n := by
  induction n with
  | zero =>
      have hc : Fintype.card (Root p 1) = 1 := by
        simpa [Root] using admissible_card_one p hp
      simp only [pathWeight, Finset.sum_const, Finset.card_univ, hc, one_nsmul, pow_zero, le_refl]
  | succ n ih =>
      rw [pathWeight_total_step, pow_succ]
      calc
        _ ≤ ∑ r : Root p (n + 1), pathWeight p (by omega) w n r * L := by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul_of_nonneg_left (hrow n r)
            (pathWeight_nonneg p (by omega) w hw n r)
        _ = (∑ r : Root p (n + 1), pathWeight p (by omega) w n r) * L := by
          rw [Finset.sum_mul]
        _ ≤ L ^ n * L := mul_le_mul_of_nonneg_right ih hL

/-- Bad edges may be chosen separately at every depth and parent. -/
abbrev BadRows (p : ℕ) := (n : ℕ) → Root p (n + 1) → Finset (Fin p)

/-- Number of marked edges on the unique path to a root. -/
def badPathCount (p : ℕ) (hp : 0 < p) (B : BadRows p) :
    (n : ℕ) → Root p (n + 1) → ℕ
  | 0, _ => 0
  | n + 1, r =>
      badPathCount p hp B n (parentRoot p (n + 1) hp (by omega) r) +
        if lastRootDigit p (n + 1) hp r ∈ B n (parentRoot p (n + 1) hp (by omega) r)
        then 1 else 0

/-- An exponential multiplier: A on marked edges, one on other edges. -/
def badMultiplier (p : ℕ) (B : BadRows p) (A : ℝ) : StepWeight p :=
  fun n r t => if t ∈ B n r then A else 1

theorem badMultiplier_nonneg (p : ℕ) (B : BadRows p) (A : ℝ) (hA : 1 ≤ A)
    (n : ℕ) (r : Root p (n + 1)) (t : Fin p) :
    0 ≤ badMultiplier p B A n r t := by
  unfold badMultiplier
  split <;> linarith

theorem badMultiplier_path (p : ℕ) (hp : 0 < p) (B : BadRows p) (A : ℝ)
    (n : ℕ) (r : Root p (n + 1)) :
    pathWeight p hp (badMultiplier p B A) n r = A ^ badPathCount p hp B n r := by
  induction n with
  | zero => simp [pathWeight, badPathCount]
  | succ n ih =>
      rw [pathWeight, badPathCount, ih, pow_add]
      unfold badMultiplier
      by_cases ht : lastRootDigit p (n + 1) hp r ∈
          B n (parentRoot p (n + 1) hp (by omega) r) <;> simp [ht]

/-- Exact one-step exponential moment. -/
theorem badMultiplier_row (p : ℕ) (B : BadRows p) (A : ℝ) (w : StepWeight p)
    (n : ℕ) (r : Root p (n + 1)) :
    (∑ t : Fin p, w n r t * badMultiplier p B A n r t) =
      (∑ t : Fin p, w n r t) + (A - 1) * (∑ t ∈ B n r, w n r t) := by
  have he (t : Fin p) : w n r t * badMultiplier p B A n r t =
      w n r t + (A - 1) * (if t ∈ B n r then w n r t else 0) := by
    by_cases ht : t ∈ B n r <;> simp [badMultiplier, ht] <;> ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter (fun t : Fin p => t ∈ B n r)) = B n r := by
    ext t
    simp
  rw [hfilter]

/-- Local marked-edge mass controls the exponential moment over the whole tree. -/
theorem badPath_moment_bound (p : ℕ) (hp : 2 < p) (B : BadRows p) (A ν : ℝ)
    (w : StepWeight p) (hA : 1 ≤ A) (hν : 0 ≤ ν)
    (hw : ∀ n r t, 0 ≤ w n r t) (hrow : ∀ n r, (∑ t : Fin p, w n r t) ≤ 1)
    (hbad : ∀ n r, (∑ t ∈ B n r, w n r t) ≤ ν) (n : ℕ) :
    (∑ r : Root p (n + 1), pathWeight p (by omega) w n r *
      A ^ badPathCount p (by omega) B n r) ≤ (1 + (A - 1) * ν) ^ n := by
  let v : StepWeight p := fun j r t => w j r t * badMultiplier p B A j r t
  have hv : ∀ j r t, 0 ≤ v j r t := fun j r t =>
    mul_nonneg (hw j r t) (badMultiplier_nonneg p B A hA j r t)
  have hr : ∀ j r, (∑ t : Fin p, v j r t) ≤ 1 + (A - 1) * ν := by
    intro j r
    change (∑ t : Fin p, w j r t * badMultiplier p B A j r t) ≤ _
    rw [badMultiplier_row]
    exact add_le_add (hrow j r) (mul_le_mul_of_nonneg_left (hbad j r) (sub_nonneg.mpr hA))
  have hL : 0 ≤ 1 + (A - 1) * ν := by
    have h := mul_nonneg (sub_nonneg.mpr hA) hν
    linarith
  have hh := pathWeight_total_le_pow p hp v _ hv hr hL n
  change (∑ r : Root p (n + 1), pathWeight p (by omega)
    (fun j r t => w j r t * badMultiplier p B A j r t) n r) ≤ _ at hh
  simpa only [pathWeight_mul, badMultiplier_path] using hh

/-- Tail bound for the number of marked edges; no independence hypothesis. -/
theorem badPath_tail_bound (p : ℕ) (hp : 2 < p) (B : BadRows p) (A ν : ℝ)
    (w : StepWeight p) (hA : 1 ≤ A) (hν : 0 ≤ ν)
    (hw : ∀ n r t, 0 ≤ w n r t) (hrow : ∀ n r, (∑ t : Fin p, w n r t) ≤ 1)
    (hbad : ∀ n r, (∑ t ∈ B n r, w n r t) ≤ ν) (n h : ℕ) :
    (∑ r : Root p (n + 1), if h ≤ badPathCount p (by omega) B n r then
      pathWeight p (by omega) w n r else 0) ≤ (1 + (A - 1) * ν) ^ n / A ^ h := by
  have hA0 : 0 < A := by linarith
  have hm := weighted_event_bound
    (fun r : Root p (n + 1) => pathWeight p (by omega) w n r)
    (fun r : Root p (n + 1) => A ^ badPathCount p (by omega) B n r)
    (fun r : Root p (n + 1) => h ≤ badPathCount p (by omega) B n r)
    (A ^ h) (fun r => pathWeight_nonneg p (by omega) w hw n r)
    (fun _ => pow_nonneg hA0.le _) (fun r hr => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
      rw [hd, pow_add]
      have hh : 1 ≤ A ^ d := one_le_pow₀ hA
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (pow_nonneg hA0.le h))
  apply (le_div_iff₀ (pow_pos hA0 h)).2
  rw [mul_comm]
  exact hm.trans (badPath_moment_bound p hp B A ν w hA hν hw hrow hbad n)

/-- Under uniform digit sampling, the marked row mass is its relative size. -/
theorem uniformEdge_bad_mass (p : ℕ) (B : BadRows p) (n : ℕ) (r : Root p (n + 1)) :
    (∑ t ∈ B n r, uniformEdge p n r t) = ((B n r).card : ℝ) / (p : ℝ) := by
  simp [uniformEdge, nsmul_eq_mul, div_eq_mul_inv]

/-- The exact uniform-root version of the exceptional-path bound. -/
theorem uniform_badPath_tail (p : ℕ) (hp : 2 < p) (B : BadRows p) (A ν : ℝ)
    (hA : 1 ≤ A) (hν : 0 ≤ ν)
    (hbad : ∀ n r, ((B n r).card : ℝ) / (p : ℝ) ≤ ν) (n h : ℕ) :
    (∑ r : Root p (n + 1), if h ≤ badPathCount p (by omega) B n r then
      1 / (p : ℝ) ^ n else 0) ≤ (1 + (A - 1) * ν) ^ n / A ^ h := by
  have hb : ∀ j r, (∑ t ∈ B j r, uniformEdge p j r t) ≤ ν := by
    intro j r
    rw [uniformEdge_bad_mass]
    exact hbad j r
  have ht := badPath_tail_bound p hp B A ν (uniformEdge p) hA hν
    (uniformEdge_nonneg p) (fun j r => (uniformEdge_row p (by omega) j r).le) hb n h
  simpa only [uniform_path_exact] using ht

/-- Choosing A = 1/ν recovers the simple 2^n ν^h exceptional-event bound. -/
theorem uniform_badPath_tail_simple (p : ℕ) (hp : 2 < p) (B : BadRows p) (ν : ℝ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hbad : ∀ n r, ((B n r).card : ℝ) / (p : ℝ) ≤ ν) (n h : ℕ) :
    (∑ r : Root p (n + 1), if h ≤ badPathCount p (by omega) B n r then
      1 / (p : ℝ) ^ n else 0) ≤ (2 : ℝ) ^ n * ν ^ h := by
  have hA : 1 ≤ 1 / ν := by
    apply (le_div_iff₀ hν).2
    simpa using hν1
  have he : 1 + (1 / ν - 1) * ν = 2 - ν := by
    field_simp [hν.ne'] <;> ring
  have hpow : (2 - ν) ^ n ≤ (2 : ℝ) ^ n := by
    apply pow_le_pow_left₀ <;> linarith
  have ht := uniform_badPath_tail p hp B (1 / ν) ν hA hν.le hbad n h
  rw [he] at ht
  simp only [div_eq_mul_inv, one_mul, inv_pow, inv_inv] at ht
  simpa only [one_div] using
    (ht.trans (mul_le_mul_of_nonneg_right hpow (pow_nonneg hν.le h)))

/-- A finite second-moment estimate gives the size of a large-value set. -/
theorem largeValue_card_sq {X : Type*} [Fintype X] (f : X → ℂ) (η : ℝ) (hη : 0 < η) :
    ((Finset.univ.filter (fun x => η < ‖f x‖)).card : ℝ) * η ^ 2 ≤
      ∑ x, ‖f x‖ ^ 2 := by
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => η < ‖f x‖), η ^ 2 := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => η < ‖f x‖), ‖f x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      have hs := mul_le_mul hh.le hh.le hη.le (norm_nonneg (f x))
      simpa only [pow_two] using hs
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro x _ _
      positivity

end
end Nice11
