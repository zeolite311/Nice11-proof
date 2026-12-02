import Nice11.GreedyDrift

/-! Stage 10B4: exact Fourier increments and their representation by the
actual greedy tree rows. No changes to the frozen target or earlier lemmas. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 4000000

variable {p : ℕ} [NeZero p]

/-- The child alphabet consists of the old labels and the two new labels. -/
theorem usedLabels_child_insert (r t j : ℕ) (hp : 0 < p) :
    usedLabels p (r+t*p^j) (j+1) =
      insert (nextSquare p r t j) (insert (nextCube p r t j) (usedLabels p r j)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    rcases index_old_or_new j i with ⟨b, rfl⟩ | hi'
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨b, Finset.mem_univ b, by rw [old_output_unchanged p r t j hp b] at hi; exact hi⟩
    · rcases fin_two_cases i.1 with hb | hb
      · rw [hi', hb, next_square_label] at hi
        rw [← hi]
        exact Finset.mem_insert_self _ _
      · rw [hi', hb, next_cube_label] at hi
        rw [← hi]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_image.mpr ⟨nextIndex j 0, Finset.mem_univ _, next_square_label p r t j⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_image.mpr ⟨nextIndex j 1, Finset.mem_univ _, next_cube_label p r t j⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        apply Finset.mem_image.mpr
        refine ⟨oldIndex j i, Finset.mem_univ _, ?_⟩
        rw [old_output_unchanged p r t j hp i]
        exact hi

/-- A valid child removes exactly two distinct available labels pointwise. -/
theorem freeIndicator_child_exact (r t j : ℕ) (hp : 0 < p)
    (hv : valid p (r+t*p^j) (j+1)) (x : ZMod p) :
    occupiedIndicator (freeLabels p r j) x -
      occupiedIndicator (freeLabels p (r+t*p^j) (j+1)) x =
      (if x = nextSquare p r t j then (1 : ℂ) else 0) +
      (if x = nextCube p r t j then (1 : ℂ) else 0) := by
  obtain ⟨_, hs, hc, hsc⟩ := (valid_child_iff p r t j hp).mp hv
  simp only [freeLabels, usedLabels_child_insert r t j hp]
  by_cases hS : x = nextSquare p r t j
  · subst x
    simp [occupiedIndicator, hs, hsc]
  · by_cases hC : x = nextCube p r t j
    · subst x
      simp [occupiedIndicator, hc, hS]
    · by_cases hx : x ∈ usedLabels p r j
      · simp [occupiedIndicator, hx, hS, hC]
      · simp [occupiedIndicator, hx, hS, hC]

/-- Exact unnormalized mass removed from a Fourier mode. -/
theorem freeCoeff_child_exact (r t j : ℕ) (hp : 0 < p)
    (hv : valid p (r+t*p^j) (j+1)) (a : ZMod p) :
    fourierCoeff (occupiedIndicator (freeLabels p r j)) a -
      fourierCoeff (occupiedIndicator (freeLabels p (r+t*p^j) (j+1))) a =
      pairCharacter r t j a / (p : ℂ) := by
  rw [fourierCoeff_formula, fourierCoeff_formula, ← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (fun z : ℂ => z / (p : ℂ))
  calc
    _ = ∑ x : ZMod p, (digitCharacter a x *
        (if x = nextSquare p r t j then (1 : ℂ) else 0) +
        digitCharacter a x * (if x = nextCube p r t j then (1 : ℂ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      change digitCharacter a x * occupiedIndicator (freeLabels p r j) x -
        digitCharacter a x * occupiedIndicator (freeLabels p (r+t*p^j) (j+1)) x = _
      rw [← mul_sub, freeIndicator_child_exact r t j hp hv x, mul_add] <;> rfl
    _ = _ := by
      simp [Finset.sum_add_distrib, mul_ite, pairCharacter]

/-- Uniform successful-child averaging is exactly the complex greedy row.
This also holds for empty rows (both sides are zero). -/
theorem greedyComplexRow_eq (n : ℕ) (r : Root p (n+1)) (f : Fin p → ℂ) :
    (∑ t : Fin p, (greedyEdge p n r t : ℂ) * f t) =
      (∑ t ∈ successfulDigits p r.val (n+1), f t) /
        ((successfulDigits p r.val (n+1)).card : ℂ) := by
  let A := successfulDigits p r.val (n+1)
  calc
    _ = ∑ t : Fin p, if t ∈ A then f t / (A.card : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ∈ A
      · have ht' : t ∈ successfulDigits p r.val (n+1) := ht
        simp [greedyEdge, A, ht', div_eq_mul_inv, mul_comm]
      · have ht' : t ∉ successfulDigits p r.val (n+1) := ht
        simp [greedyEdge, ht, ht']
    _ = _ := by
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter (fun t : Fin p => t ∈ A)) = A := by
        ext t
        simp
      rw [hfilter, Finset.sum_div]

/-- The greedy-tree expectation of a pair is the previously proved row mean. -/
theorem greedyPairRow_eq (n : ℕ) (r : Root p (n+1)) (a : ZMod p) :
    (∑ t : Fin p, (greedyEdge p n r t : ℂ) * pairCharacter r.val t.val (n+1) a) =
      pairRowMean r.val (n+1) a := by
  rw [greedyComplexRow_eq] <;> rfl

/-- Exact two-step expectation of the second increment, on the root tree. -/
theorem greedyPairTwoStep_eq (n : ℕ) (r : Root p (n+2)) (a : ZMod p) :
    (∑ t : Fin p, (greedyEdge p (n+1) r t : ℂ) *
      (∑ u : Fin p, (greedyEdge p (n+2) (childRoot p (n+2) (by omega) r t) u : ℂ) *
        pairCharacter (childRoot p (n+2) (by omega) r t).val u.val (n+3) a)) =
      (∑ t ∈ successfulDigits p r.val (n+2),
        pairRowMean (r.val+t.val*p^(n+2)) (n+3) a) /
        ((successfulDigits p r.val (n+2)).card : ℂ) := by
  simp_rw [greedyPairRow_eq]
  rw [greedyComplexRow_eq] <;> rfl

/-- A fixed positive fraction of children is available throughout the
linear-depth range; no Fourier assumption is needed for this step. -/
theorem successfulDigits_fraction (r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) (γ : ℝ)
    (hdepth : γ * (p : ℝ) + 4 * (j : ℝ) + 1 ≤ (p : ℝ)) :
    γ * (p : ℝ) ≤ ((successfulDigits p r j).card : ℝ) := by
  have h := successfulDigits_lower p r j hp hp8 hj hr hv
  have h' : (p : ℝ) ≤ ((successfulDigits p r j).card : ℝ) + 4 * (j : ℝ) + 1 := by
    exact_mod_cast h
  linarith

/-- The two-step drift inequality on actual greedy-tree rows, with both
successful-child fraction hypotheses supplied by the deterministic depth bound. -/
theorem greedyPairTwoStep_drift (n : ℕ) (r : Root p (n+2)) (hp : Nat.Prime p)
    (hp8 : 8 < p) (hv : valid p r.val (n+2)) (a : ZMod p) (ha : a ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) (γ e : ℝ) (hγ : 0 < γ) (he : 0 < e)
    (hdepth : γ * (p : ℝ) + 4 * ((n : ℝ)+3) + 1 ≤ (p : ℝ))
    (hcoeff : ∀ b : ZMod p, b ≠ 0 →
      ‖fourierCoeff (occupiedIndicator (freeLabels p r.val (n+2))) b‖ ≤ e) :
    ‖∑ t : Fin p, (greedyEdge p (n+1) r t : ℂ) *
      (∑ u : Fin p, (greedyEdge p (n+2) (childRoot p (n+2) (by omega) r t) u : ℂ) *
        pairCharacter (childRoot p (n+2) (by omega) r t).val u.val (n+3) a)‖ ≤
      (24*e/γ + 10/(p : ℝ))/γ := by
  rw [greedyPairTwoStep_eq]
  have hr := ((mem_admissible_iff p (n+2) r.val).1 r.property).2
  apply pairRowMean_child_drift r.val n hp hp8 hr hv a ha h3 γ e hγ he
  · apply successfulDigits_fraction r.val (n+2) hp hp8 (by omega) hr hv γ
    push_cast
    linarith
  · intro t ht
    have hs := (mem_successfulDigits p r.val (n+2) t).mp ht
    have hs2 : (r.val+t.val*p^(n+2)) % p = 2 := by
      rw [child_units p r.val t.val (n+2) (by omega), hr]
    apply successfulDigits_fraction _ (n+3) hp hp8 (by omega) hs2 hs γ
    push_cast
    exact hdepth
  · exact hcoeff

end
end Nice11
