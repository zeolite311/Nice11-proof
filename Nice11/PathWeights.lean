import Nice11.SuccessfulChildren

/-! Stage 3C: finite path weights on the exact root tree. -/

open scoped BigOperators
open Classical

namespace Nice11

noncomputable section

/-- Reindex a sum over roots by their unique parent and last digit. -/
theorem sum_root_children (p j : ℕ) (hp : 0 < p) (hj : 0 < j)
    (f : Root p (j + 1) → ℝ) :
    (∑ s, f s) = ∑ r : Root p j, ∑ t : Fin p, f (childRoot p j hj r t) := by
  classical
  let e := rootStepEquiv p j hp hj
  have h : (∑ x : Root p j × Fin p, f (e x)) = ∑ s, f s := by
    exact Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [← h, Fintype.sum_prod_type]
  rfl

/-- The only admissible root at depth one is valid for p > 8. -/
theorem root_valid_one (p : ℕ) (hp : 8 < p) (r : Root p 1) : valid p r.val 1 := by
  have hr := (mem_admissible_iff p 1 r.val).1 r.property
  rw [pow_one] at hr
  have h2 : r.val = 2 := (Nat.mod_eq_of_lt hr.1).symm.trans hr.2
  rw [h2]
  intro a b hab
  have ha0 : a.2.val = 0 := by have h := a.2.isLt; omega
  have hb0 : b.2.val = 0 := by have h := b.2.isLt; omega
  apply Prod.ext
  · rcases fin_two_cases a.1 with ha | ha <;> rcases fin_two_cases b.1 with hb | hb
    · exact ha.trans hb.symm
    · exfalso
      norm_num [outputDigit, digit, ha0, hb0, ha, hb,
        Nat.mod_eq_of_lt (show 4 < p by omega), Nat.mod_eq_of_lt hp] at hab
    · exfalso
      norm_num [outputDigit, digit, ha0, hb0, ha, hb,
        Nat.mod_eq_of_lt (show 4 < p by omega), Nat.mod_eq_of_lt hp] at hab
    · exact ha.trans hb.symm
  · exact Fin.ext (ha0.trans hb0.symm)

/-- A step weight may depend on the entire parent prefix, not just its depth. -/
abbrev StepWeight (p : ℕ) := (n : ℕ) → Root p (n + 1) → Fin p → ℝ

/-- Product of weights along the unique root path; n counts extensions of root 2. -/
def pathWeight (p : ℕ) (hp : 0 < p) (w : StepWeight p) :
    (n : ℕ) → Root p (n + 1) → ℝ
  | 0, _ => 1
  | n + 1, s =>
      pathWeight p hp w n (parentRoot p (n + 1) hp (by omega) s) *
        w n (parentRoot p (n + 1) hp (by omega) s) (lastRootDigit p (n + 1) hp s)

/-- The path product really multiplies by the chosen edge at a child. -/
theorem pathWeight_child (p : ℕ) (hp : 0 < p) (w : StepWeight p) (n : ℕ)
    (r : Root p (n + 1)) (t : Fin p) :
    pathWeight p hp w (n + 1) (childRoot p (n + 1) (by omega) r t) =
      pathWeight p hp w n r * w n r t := by
  have he := (rootStepEquiv p (n + 1) hp (by omega)).left_inv (r, t)
  have hr : parentRoot p (n + 1) hp (by omega)
      (childRoot p (n + 1) (by omega) r t) = r :=
    congrArg (fun x : Root p (n + 1) × Fin p => x.1) he
  have ht : lastRootDigit p (n + 1) hp (childRoot p (n + 1) (by omega) r t) = t :=
    congrArg (fun x : Root p (n + 1) × Fin p => x.2) he
  simp only [pathWeight, hr, ht]

theorem pathWeight_nonneg (p : ℕ) (hp : 0 < p) (w : StepWeight p)
    (hw : ∀ n r t, 0 ≤ w n r t) (n : ℕ) (r : Root p (n + 1)) :
    0 ≤ pathWeight p hp w n r := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
      rw [pathWeight]
      exact mul_nonneg (ih _) (hw _ _ _)

/-- Pointwise multiplication of edge weights multiplies complete path weights. -/
theorem pathWeight_mul (p : ℕ) (hp : 0 < p) (u v : StepWeight p)
    (n : ℕ) (r : Root p (n + 1)) :
    pathWeight p hp (fun j s t => u j s t * v j s t) n r =
      pathWeight p hp u n r * pathWeight p hp v n r := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
      simp only [pathWeight, ih]
      ring

/-- Exact transfer identity for the sum of path weights at the next depth. -/
theorem pathWeight_total_step (p : ℕ) (hp : 0 < p) (w : StepWeight p) (n : ℕ) :
    (∑ s : Root p (n + 2), pathWeight p hp w (n + 1) s) =
      ∑ r : Root p (n + 1), pathWeight p hp w n r * (∑ t : Fin p, w n r t) := by
  classical
  rw [sum_root_children p (n + 1) hp (by omega)]
  apply Finset.sum_congr rfl
  intro r _
  simp only [pathWeight_child, Finset.mul_sum]

/-- Substochastic rows imply total mass at most one. This is the upper-bound
    supermartingale calculation, without a measure-theoretic probability space. -/
theorem pathWeight_total_le_one (p : ℕ) (hp : 2 < p) (w : StepWeight p)
    (hw : ∀ n r t, 0 ≤ w n r t) (hrow : ∀ n r, (∑ t : Fin p, w n r t) ≤ 1)
    (n : ℕ) :
    (∑ r : Root p (n + 1), pathWeight p (by omega) w n r) ≤ 1 := by
  classical
  induction n with
  | zero =>
      have hc : Fintype.card (Root p 1) = 1 := by
        simpa [Root] using admissible_card_one p hp
      simp only [pathWeight, Finset.sum_const, Finset.card_univ, hc, one_nsmul, le_refl]
  | succ n ih =>
      rw [pathWeight_total_step]
      apply le_trans _ ih
      apply Finset.sum_le_sum
      intro r _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrow n r)
        (pathWeight_nonneg p (by omega) w hw n r)

/-- Unrestricted uniform root extension, killed on invalid children. -/
def survivalEdge (p : ℕ) : StepWeight p := fun n r t =>
  if t ∈ successfulDigits p r.val (n + 1) then 1 / (p : ℝ) else 0

/-- Greedy extension: uniform on the successful children, zero elsewhere. -/
def greedyEdge (p : ℕ) : StepWeight p := fun n r t =>
  if t ∈ successfulDigits p r.val (n + 1) then
    1 / ((successfulDigits p r.val (n + 1)).card : ℝ) else 0

/-- The successful fraction of unrestricted children at a parent. -/
def survivalFactor (p : ℕ) : StepWeight p := fun n r _ =>
  ((successfulDigits p r.val (n + 1)).card : ℝ) / (p : ℝ)

theorem greedyEdge_nonneg (p : ℕ) (n : ℕ) (r : Root p (n + 1)) (t : Fin p) :
    0 ≤ greedyEdge p n r t := by
  unfold greedyEdge
  split <;> positivity

/-- At every nonempty row, the greedy distribution sums to one. -/
theorem greedyEdge_row_one (p : ℕ) (n : ℕ) (r : Root p (n + 1))
    (hc : 0 < (successfulDigits p r.val (n + 1)).card) :
    (∑ t : Fin p, greedyEdge p n r t) = 1 := by
  classical
  let A := successfulDigits p r.val (n + 1)
  have hA : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
  change (∑ t : Fin p, if t ∈ A then 1 / (A.card : ℝ) else 0) = 1
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter (fun t : Fin p => t ∈ A)) = A := by
    ext t
    simp
  rw [hfilter]
  simp [nsmul_eq_mul, mul_div_assoc, hA]

/-- Exact local change of measure, including the empty-row case. -/
theorem survivalEdge_factor (p : ℕ) (n : ℕ) (r : Root p (n + 1)) (t : Fin p) :
    survivalEdge p n r t = greedyEdge p n r t * survivalFactor p n r t := by
  classical
  unfold survivalEdge greedyEdge survivalFactor
  by_cases ht : t ∈ successfulDigits p r.val (n + 1)
  · have hc : (0 : ℝ) < ((successfulDigits p r.val (n + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
    simp only [if_pos ht]
    calc
      1 / (p : ℝ) = (1 / ((successfulDigits p r.val (n + 1)).card : ℝ) *
          ((successfulDigits p r.val (n + 1)).card : ℝ)) / (p : ℝ) := by
        rw [div_mul_cancel₀ _ hc.ne']
      _ = _ := by rw [mul_div_assoc]
  · simp [ht]

/-- Killed uniform mass at an actual root is p^{-n} if valid, zero otherwise. -/
theorem survival_path_exact (p : ℕ) (hp8 : 8 < p) (n : ℕ) (s : Root p (n + 1)) :
    pathWeight p (by omega) (survivalEdge p) n s =
      if valid p s.val (n + 1) then 1 / (p : ℝ) ^ n else 0 := by
  classical
  induction n with
  | zero => simp [pathWeight, root_valid_one p hp8 s]
  | succ n ih =>
      let e := rootStepEquiv p (n + 1) (by omega) (by omega)
      obtain ⟨⟨r, t⟩, he⟩ := e.surjective s
      change childRoot p (n + 1) (by omega) r t = s at he
      subst s
      rw [pathWeight_child, ih]
      have ht : t ∈ successfulDigits p r.val (n + 1) ↔
          valid p (childRoot p (n + 1) (by omega) r t).val (n + 2) :=
        mem_successfulDigits p r.val (n + 1) t
      by_cases hv : valid p (childRoot p (n + 1) (by omega) r t).val (n + 2)
      · have hr := valid_child_prefix p r.val t.val (n + 1) (by omega) hv
        simp only [survivalEdge, if_pos hr, if_pos (ht.mpr hv), if_pos hv, pow_succ]
        rw [div_mul_div_comm, one_mul]
      · simp [survivalEdge, ht, hv]

/-- Greedy mass is supported on valid roots. -/
theorem greedy_path_zero (p : ℕ) (hp8 : 8 < p) (n : ℕ) (s : Root p (n + 1))
    (hv : ¬ valid p s.val (n + 1)) : pathWeight p (by omega) (greedyEdge p) n s = 0 := by
  classical
  cases n with
  | zero => exact False.elim (hv (root_valid_one p hp8 s))
  | succ n =>
      let e := rootStepEquiv p (n + 1) (by omega) (by omega)
      obtain ⟨⟨r, t⟩, he⟩ := e.surjective s
      change childRoot p (n + 1) (by omega) r t = s at he
      subst s
      have ht : t ∉ successfulDigits p r.val (n + 1) := by
        intro ht
        exact hv ((mem_successfulDigits p r.val (n + 1) t).mp ht)
      rw [pathWeight_child]
      simp [greedyEdge, ht]

/-- The greedy law has total mass one up to every depth in the guaranteed range. -/
theorem greedy_path_total (p : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (n : ℕ) (hdepth : 4 * n + 1 < p) :
    (∑ s : Root p (n + 1), pathWeight p hp.pos (greedyEdge p) n s) = 1 := by
  classical
  induction n with
  | zero =>
      have hc : Fintype.card (Root p 1) = 1 := by
        simpa [Root] using admissible_card_one p (by omega)
      simp only [pathWeight, Finset.sum_const, Finset.card_univ, hc, one_nsmul, le_refl]
  | succ n ih =>
      rw [pathWeight_total_step, ← ih (by omega)]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hv : valid p r.val (n + 1)
      · have hr := ((mem_admissible_iff p (n + 1) r.val).1 r.property).2
        have hc := successfulDigits_pos p r.val (n + 1) hp hp8 (by omega) hr hv (by omega)
        rw [greedyEdge_row_one p n r hc, mul_one]
      · rw [greedy_path_zero p hp8 n r hv, zero_mul]

/-- Sum of the killed uniform mass is exactly the frozen target probability. -/
theorem probability_eq_survival_sum (p : ℕ) (hp8 : 8 < p) (n : ℕ) :
    probability p (n + 1) =
      ∑ r : Root p (n + 1), pathWeight p (by omega) (survivalEdge p) n r := by
  classical
  unfold probability
  rw [admissible_card_power p n (by omega)]
  simp only [survival_path_exact p hp8, Nat.cast_pow]
  change ((goodRoots p (n + 1)).card : ℝ) / (p : ℝ) ^ n =
    ∑ r ∈ (admissibleRoots p (n + 1)).attach,
      if valid p r.val (n + 1) then 1 / (p : ℝ) ^ n else 0
  rw [Finset.sum_attach (f := fun r : ℕ => if valid p r (n + 1) then 1 / (p : ℝ) ^ n else 0)]
  rw [← Finset.sum_filter]
  change _ = ∑ _r ∈ goodRoots p (n + 1), 1 / (p : ℝ) ^ n
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- Exact finite importance-sampling identity P = E_greedy W. -/
theorem probability_eq_greedy_weighted_sum (p : ℕ) (hp8 : 8 < p) (n : ℕ) :
    probability p (n + 1) = ∑ r : Root p (n + 1),
      pathWeight p (by omega) (greedyEdge p) n r *
        pathWeight p (by omega) (survivalFactor p) n r := by
  classical
  rw [probability_eq_survival_sum p hp8 n]
  have h : survivalEdge p = fun j r t => greedyEdge p j r t * survivalFactor p j r t := by
    funext j r t
    exact survivalEdge_factor p j r t
  rw [h]
  simp only [pathWeight_mul]

end
end Nice11
