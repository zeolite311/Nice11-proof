import Nice11.TreeNormalizers

/-! Stage 9A: pathwise bounds on the two likelihood factors. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 4000000

variable {p : ℕ} [NeZero p] {Y : Type*}

/-- Higher root digits cannot affect availability at earlier depths. -/
theorem availableDigit_child_prefix (r t j l : ℕ) (hjl : j ≤ l) :
    availableDigit p (r + t * p ^ l) j = availableDigit p r j := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h (i : Fin 2 × Fin j) :
      outputDigit p (r + t * p ^ l) j i = outputDigit p r j i := by
    have hi : i.2.val < l := lt_of_lt_of_le i.2.isLt hjl
    by_cases hb : i.1.val = 0
    · simpa only [outputDigit, hb, if_pos] using
        square_prefix_unchanged p r t i.2.val l hp hi
    · simpa only [outputDigit, if_neg hb] using
        cube_prefix_unchanged p r t i.2.val l hp hi
  have hs : usedLabels p (r + t * p ^ l) j = usedLabels p r j := by
    unfold usedLabels
    apply congrArg (fun f : Fin 2 × Fin j → ZMod p => Finset.univ.image f)
    funext i
    rw [h i]
  funext x
  simp only [availableDigit, hs]

theorem pathPairLog_child_prefix (π : ZMod p → Y) (δ : ℝ) (r t j l : ℕ)
    (hj : j < l) : pathPairLog π (r + t * p ^ l) δ j = pathPairLog π r δ j := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  unfold pathPairLog
  rw [availableDigit_child_prefix r t j l hj.le]
  simp only [nextSquare, nextCube, zero_mul, add_zero,
    square_prefix_unchanged p r t j l hp hj, cube_prefix_unchanged p r t j l hp hj]

theorem pairDenominator_child_exp (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (r : Root p (n+1)) (t : Fin p) :
    pairDenominator π δ n r t =
      Real.exp (pathPairLog π (r.val + t.val * p ^ (n+1)) δ (n+1)) := by
  have ha := availableDigit_child_prefix (p := p) r.val t.val (n+1) (n+1) (le_refl _)
  unfold pairDenominator pathPairLog
  rw [ha, Real.exp_add]
  have hy : nextSquare p (r.val + t.val * p^(n+1)) 0 (n+1) = nextSquare p r.val t.val (n+1) := by
    simp only [nextSquare, zero_mul, add_zero]
  have hz : nextCube p (r.val + t.val * p^(n+1)) 0 (n+1) = nextCube p r.val t.val (n+1) := by
    simp only [nextCube, zero_mul, add_zero]
  rw [hy, hz]
  have hs := (cellAverage_bounds π (availableDigit p r.val (n+1))
    (availableDigit_bounds p r.val (n+1)) (nextSquare p r.val t.val (n+1))).1
  have hc := (cellAverage_bounds π (availableDigit p r.val (n+1))
    (availableDigit_bounds p r.val (n+1)) (nextCube p r.val t.val (n+1))).1
  rw [Real.exp_log (show 0 < cellAverage π (availableDigit p r.val (n+1))
      (nextSquare p r.val t.val (n+1)) + δ by linarith),
    Real.exp_log (show 0 < cellAverage π (availableDigit p r.val (n+1))
      (nextCube p r.val t.val (n+1)) + δ by linarith)]

theorem pairDenominator_path_exp (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (hp8 : 8 < p) (n : ℕ) (s : Root p (n+1)) :
    pathWeight p (by omega) (pairDenominator π δ) n s =
      Real.exp (∑ j ∈ Finset.range n, pathPairLog π s.val δ (j+1)) := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
      let e := rootStepEquiv p (n+1) (by omega) (by omega)
      obtain ⟨⟨r,t⟩, he⟩ := e.surjective s
      change childRoot p (n+1) (by omega) r t = s at he
      subst s
      have hsum : (∑ j ∈ Finset.range n, pathPairLog π r.val δ (j+1)) =
          ∑ j ∈ Finset.range n, pathPairLog π (r.val + t.val * p^(n+1)) δ (j+1) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (pathPairLog_child_prefix π δ r.val t.val (j+1) (n+1)
          (by have := Finset.mem_range.mp hj; omega)).symm
      rw [pathWeight_child, ih, pairDenominator_child_exp π δ hδ, hsum, Finset.sum_range_succ, Real.exp_add] <;> rfl

theorem pairDenominator_path_bound (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (hp8 : 8 < p) (n : ℕ) (s : Root p (n+1)) (hv : valid p s.val (n+1)) :
    pathWeight p (by omega) (pairDenominator π δ) n s ≤
      Real.exp ((p : ℝ) * depletionPotential δ (1 - 2 * ((n+1 : ℕ) : ℝ) / (p : ℝ)) +
        ((Finset.univ.image π).card : ℝ) * (2 * (Real.log (1+δ) - Real.log δ))) := by
  rw [pairDenominator_path_exp π δ hδ hp8]
  exact Real.exp_le_exp.mpr (valid_path_pair_depletion_after_first π s.val n δ hδ hv)

/-- A path is regular when every depth of its fixed integer has regular residual. -/
def fullPathRegular (π : ZMod p → Y) (r k : ℕ) (δ ε : ℝ) : Prop :=
  ∀ j ≤ k, offsetRegular π r j δ ε

theorem fullPathRegular_parent (π : ZMod p → Y) (δ ε : ℝ) (n : ℕ)
    (r : Root p (n+1)) (t : Fin p)
    (h : fullPathRegular π (r.val + t.val * p ^ (n+1)) (n+2) δ ε) :
    fullPathRegular π r.val (n+1) δ ε := by
  intro j hj
  have hh := h j (by omega)
  unfold offsetRegular offsetResidual at hh ⊢
  rw [availableDigit_child_prefix r.val t.val j (n+1) hj] at hh
  exact hh

theorem badPathCount_child (hp : 0 < p) (B : BadRows p) (n : ℕ)
    (r : Root p (n+1)) (t : Fin p) :
    badPathCount p hp B (n+1) (childRoot p (n+1) (by omega) r t) =
      badPathCount p hp B n r + (if t ∈ B n r then 1 else 0) := by
  have he := (rootStepEquiv p (n+1) hp (by omega)).left_inv (r,t)
  have hr : parentRoot p (n+1) hp (by omega) (childRoot p (n+1) (by omega) r t) = r :=
    congrArg (fun x : Root p (n+1) × Fin p => x.1) he
  have ht : lastRootDigit p (n+1) hp (childRoot p (n+1) (by omega) r t) = t :=
    congrArg (fun x : Root p (n+1) × Fin p => x.2) he
  simp only [badPathCount, hr, ht]

/-- Product of normalizers including the one at the terminal root.  Including
    it avoids a one-step index shift in the exceptional-edge bound. -/
theorem inclusiveNormalizer_bound (π : ZMod p → Y) (δ ε η A L : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ)
    (hA : 1 ≤ A) (hA' : 1 / δ ^ 2 ≤ A) (hL : 1 ≤ L)
    (hL' : 1 + η + (4 * (2 / δ + 1 / δ ^ 2) / δ) / (p : ℝ) ≤ L)
    (n : ℕ) (s : Root p (n+1)) (hv : valid p s.val (n+1))
    (hreg : fullPathRegular π s.val (n+1) δ ε) :
    pathWeight p hp.pos (fun j r _ => treeNormalizer π δ j r) n s * treeNormalizer π δ n s ≤
      A ^ 2 * L ^ n * A ^ badPathCount p hp.pos (exceptionalRows π δ ε η) n s := by
  let B := exceptionalRows π δ ε η
  have hAn : 0 ≤ A := by linarith
  have hLn : 0 ≤ L := by linarith
  induction n with
  | zero =>
      simp only [pathWeight, badPathCount, one_mul, pow_zero, mul_one]
      have h := (treeNormalizer_valid_bound π δ hδ hp hp8 0 s hv).trans hA'
      exact h.trans (by nlinarith [mul_nonneg hAn (sub_nonneg.mpr hA)])
  | succ n ih =>
      let e := rootStepEquiv p (n+1) hp.pos (by omega)
      obtain ⟨⟨r,t⟩, he⟩ := e.surjective s
      change childRoot p (n+1) (by omega) r t = s at he
      subst s
      have hr := valid_child_prefix p r.val t.val (n+1) hp.pos hv
      have hrr := fullPathRegular_parent π δ ε n r t hreg
      rw [pathWeight_child, badPathCount_child]
      cases n with
      | zero =>
          have h0 := (treeNormalizer_valid_bound π δ hδ hp hp8 0 r hr).trans hA'
          have h1 := (treeNormalizer_valid_bound π δ hδ hp hp8 1
            (childRoot p 1 (by omega) r t) hv).trans hA'
          have hprod := mul_le_mul h0 h1 (treeNormalizer_nonneg π δ hδ 1 _) hAn
          have hpow : 1 ≤ A ^ (badPathCount p hp.pos B 0 r + (if t ∈ B 0 r then 1 else 0)) :=
            one_le_pow₀ hA
          simp only [pathWeight, one_mul]
          change treeNormalizer π δ 0 r * treeNormalizer π δ 1
            (childRoot p 1 (by omega) r t) ≤
            A^2 * L^1 * A ^ (badPathCount p hp.pos B 0 r + (if t ∈ B 0 r then 1 else 0))
          rw [pow_one L]
          calc
            _ ≤ A^2 := by simpa only [pow_two] using hprod
            _ ≤ A^2 * L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (sq_nonneg A)
            _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg A) hLn)
      | succ m =>
          have hI := ih r hr hrr
          change pathWeight p hp.pos (fun j r _ => treeNormalizer π δ j r) (m+1) r *
            treeNormalizer π δ (m+1) r * treeNormalizer π δ (m+2)
              (childRoot p (m+2) (by omega) r t) ≤
            A^2 * L^(m+2) * A^(badPathCount p hp.pos B (m+1) r + (if t ∈ B (m+1) r then 1 else 0))
          have hz := treeNormalizer_nonneg π δ hδ (m+2) (childRoot p (m+2) (by omega) r t)
          have hZ : treeNormalizer π δ (m+2) (childRoot p (m+2) (by omega) r t) ≤
              L * A ^ (if t ∈ B (m+1) r then 1 else 0) := by
            by_cases ht : t ∈ B (m+1) r
            · rw [if_pos ht, pow_one]
              exact ((treeNormalizer_valid_bound π δ hδ hp hp8 (m+2) _ hv).trans hA').trans
                (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hAn)
            · rw [if_neg ht, pow_zero, mul_one]
              exact (treeNormalizer_unmarked_child π δ ε η hδ hp hp8 m r t hv
                (hrr (m+2) (le_refl _)) ht).trans hL'
          calc
            _ ≤ (A^2 * L^(m+1) * A^badPathCount p hp.pos B (m+1) r) *
                (L * A^(if t ∈ B (m+1) r then 1 else 0)) := by
              apply mul_le_mul hI hZ hz
              positivity
            _ = _ := by rw [pow_add A (badPathCount p hp.pos B (m+1) r) (if t ∈ B (m+1) r then 1 else 0), pow_succ L (m+1)]; ring

theorem normalizer_path_bound (π : ZMod p → Y) (δ ε η A L : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ)
    (hA : 1 ≤ A) (hA' : 1 / δ ^ 2 ≤ A) (hL : 1 ≤ L)
    (hL' : 1 + η + (4 * (2 / δ + 1 / δ ^ 2) / δ) / (p : ℝ) ≤ L)
    (n : ℕ) (s : Root p (n+1)) (hv : valid p s.val (n+1))
    (hreg : fullPathRegular π s.val (n+1) δ ε) :
    pathWeight p hp.pos (fun j r _ => treeNormalizer π δ j r) n s ≤
      A ^ 2 * L ^ n * A ^ badPathCount p hp.pos (exceptionalRows π δ ε η) n s := by
  let B := exceptionalRows π δ ε η
  have hAn : 0 ≤ A := by linarith
  cases n with
  | zero =>
      simp only [pathWeight, badPathCount, pow_zero, mul_one]
      nlinarith [mul_nonneg hAn (sub_nonneg.mpr hA)]
  | succ n =>
      let e := rootStepEquiv p (n+1) hp.pos (by omega)
      obtain ⟨⟨r,t⟩, he⟩ := e.surjective s
      change childRoot p (n+1) (by omega) r t = s at he
      subst s
      rw [pathWeight_child, badPathCount_child]
      have hr := valid_child_prefix p r.val t.val (n+1) hp.pos hv
      have hrr := fullPathRegular_parent π δ ε n r t hreg
      have hI := inclusiveNormalizer_bound π δ ε η A L hp hp8 hδ hA hA' hL hL' n r hr hrr
      have hpow : 1 ≤ A ^ (if t ∈ B n r then 1 else 0) := one_le_pow₀ hA
      change _ ≤ A^2 * L^(n+1) * A^(badPathCount p hp.pos B n r + (if t ∈ B n r then 1 else 0))
      calc
        _ ≤ A^2 * L^n * A^badPathCount p hp.pos B n r := hI
        _ ≤ (A^2 * L^n * A^badPathCount p hp.pos B n r) * (L * A^(if t ∈ B n r then 1 else 0)) := by
          have hmul : 1 ≤ L * A^(if t ∈ B n r then 1 else 0) := by
            calc
              1 ≤ L := hL
              _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (show 0 ≤ L by linarith)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul
            (show 0 ≤ A^2 * L^n * A^badPathCount p hp.pos B n r by positivity)
        _ = _ := by rw [pow_add A (badPathCount p hp.pos B n r) (if t ∈ B n r then 1 else 0), pow_succ L n]; ring

end
end Nice11
