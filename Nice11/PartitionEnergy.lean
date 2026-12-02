import Nice11.ResidualStability

/-! Stage 5C: energy increments for partition refinements and a finite stopping lemma. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable {X Y Z : Type*} [Fintype X]

/-- A finer-cell test pairs with the coarse residual exactly as it pairs with the
change of cell averages divided by the old regularized average. -/
theorem residual_refine_pairing_real (π : X → Y) (ρ : X → Z) (u g : X → ℝ)
    (δ : ℝ) (href : ∀ x y, ρ x = ρ y → π x = π y)
    (hg : CellConstant ρ g) :
    (∑ x, g x * partitionResidual π u δ x) =
      ∑ x, g x * ((cellAverage ρ u x - cellAverage π u x) /
        (cellAverage π u x + δ)) := by
  let w : X → ℝ := fun x => g x / (cellAverage π u x + δ)
  have hw : CellConstant ρ w := by
    intro x y h
    dsimp [w]
    rw [hg x y h, cellAverage_constant π u x y (href x y h)]
  have hp := cellAverage_pairing ρ u w hw
  calc
    _ = (∑ x, u x * w x) - ∑ x, cellAverage π u x * w x := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp [partitionResidual, w]
      ring
    _ = (∑ x, cellAverage ρ u x * w x) - ∑ x, cellAverage π u x * w x := by
      rw [hp]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp [w]
      ring

/-- Complex version, obtained by taking the two real components. -/
theorem residual_refine_pairing_complex (π : X → Y) (ρ : X → Z) (u : X → ℝ)
    (g : X → ℂ) (δ : ℝ) (href : ∀ x y, ρ x = ρ y → π x = π y)
    (hg : ∀ x y, ρ x = ρ y → g x = g y) :
    (∑ x, g x * (partitionResidual π u δ x : ℂ)) =
      ∑ x, g x * (((cellAverage ρ u x - cellAverage π u x) /
        (cellAverage π u x + δ) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact residual_refine_pairing_real π ρ u (fun x => (g x).re) δ href
      (fun x y h => congrArg Complex.re (hg x y h))
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    exact residual_refine_pairing_real π ρ u (fun x => (g x).im) δ href
      (fun x y h => congrArg Complex.im (hg x y h))

/-- A bounded finer-cell test cannot have a large residual pairing unless the
change of the projection is large in L1. -/
theorem residual_refine_pairing_bound (π : X → Y) (ρ : X → Z) (u : X → ℝ)
    (g : X → ℂ) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (href : ∀ x y, ρ x = ρ y → π x = π y)
    (hg : ∀ x y, ρ x = ρ y → g x = g y) (hgB : ∀ x, ‖g x‖ ≤ B) :
    ‖∑ x, g x * (partitionResidual π u δ x : ℂ)‖ ≤
      (B / δ) * ∑ x, |cellAverage ρ u x - cellAverage π u x| := by
  rw [residual_refine_pairing_complex π ρ u g δ href hg]
  calc
    _ ≤ ∑ x, ‖g x * (((cellAverage ρ u x - cellAverage π u x) /
        (cellAverage π u x + δ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (B / δ) * |cellAverage ρ u x - cellAverage π u x| := by
      apply Finset.sum_le_sum
      intro x _
      have hq := (cellAverage_bounds π u hu x).1
      have hd : 0 < cellAverage π u x + δ := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd]
      calc
        _ ≤ B * (|cellAverage ρ u x - cellAverage π u x| / δ) := by
          apply mul_le_mul (hgB x) _ (by positivity) hB
          exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (by linarith)
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

/-- Finite Cauchy-Schwarz, in the form needed for projection increments. -/
theorem refinement_l1_sq (d : X → ℝ) :
    (∑ x, |d x|) ^ 2 ≤ (Fintype.card X : ℝ) * ∑ x, d x ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun _ : X => (1 : ℝ)) (fun x => |d x|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sq_abs] using h

/-- If the normalized pairing exceeds κ B / δ, refining by the test increases
unnormalized projection energy by more than |X| κ². -/
theorem residual_refine_energy_increment (π : X → Y) (ρ : X → Z) (u : X → ℝ)
    (g : X → ℂ) (δ B κ : ℝ) (hδ : 0 < δ) (hB : 0 < B) (hκ : 0 < κ)
    (hN : 0 < (Fintype.card X : ℝ))
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (href : ∀ x y, ρ x = ρ y → π x = π y)
    (hg : ∀ x y, ρ x = ρ y → g x = g y) (hgB : ∀ x, ‖g x‖ ≤ B)
    (hlarge : (B / δ) * ((Fintype.card X : ℝ) * κ) <
      ‖∑ x, g x * (partitionResidual π u δ x : ℂ)‖) :
    (∑ x, cellAverage π u x ^ 2) + (Fintype.card X : ℝ) * κ ^ 2 <
      ∑ x, cellAverage ρ u x ^ 2 := by
  let N : ℝ := Fintype.card X
  let d : X → ℝ := fun x => cellAverage ρ u x - cellAverage π u x
  have hb := residual_refine_pairing_bound π ρ u g δ B hδ hB.le hu href hg hgB
  have ha : N * κ < ∑ x, |d x| := by
    apply lt_of_not_ge
    intro h
    have hm := mul_le_mul_of_nonneg_left h (div_pos hB hδ).le
    exact (not_lt_of_ge hm) (hlarge.trans_le hb)
  have hNκ : 0 < N * κ := mul_pos hN hκ
  have hsq : (N * κ) ^ 2 < (∑ x, |d x|) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha) (add_pos hNκ (hNκ.trans ha))]
  have hc := refinement_l1_sq d
  have hd : N * κ ^ 2 < ∑ x, d x ^ 2 := by
    apply lt_of_not_ge
    intro h
    have hm : N * (∑ x, d x ^ 2) ≤ (N * κ) ^ 2 := by
      calc
        _ ≤ N * (N * κ ^ 2) := mul_le_mul_of_nonneg_left h hN.le
        _ = _ := by ring
    exact (not_lt_of_ge (hc.trans hm)) hsq
  rw [cellAverage_refine_energy π ρ u href]
  change (∑ x, cellAverage π u x ^ 2) + N * κ ^ 2 <
    (∑ x, cellAverage π u x ^ 2) + ∑ x, d x ^ 2
  linarith only [hd]

/-- Finite family of projections: total energy is bounded by |I| |X|. -/
def familyProjectionEnergy {I : Type*} [Fintype I] (π : X → Y) (u : I → X → ℝ) : ℝ :=
  ∑ i, ∑ x, cellAverage π (u i) x ^ 2

theorem familyProjectionEnergy_nonneg {I : Type*} [Fintype I]
    (π : X → Y) (u : I → X → ℝ) : 0 ≤ familyProjectionEnergy π u := by
  unfold familyProjectionEnergy
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun x _ => sq_nonneg _))

theorem familyProjectionEnergy_le {I : Type*} [Fintype I]
    (π : X → Y) (u : I → X → ℝ) (hu : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1) :
    familyProjectionEnergy π u ≤ (Fintype.card I : ℝ) * (Fintype.card X : ℝ) := by
  unfold familyProjectionEnergy
  calc
    _ ≤ ∑ _i : I, (Fintype.card X : ℝ) :=
      Finset.sum_le_sum (fun i _ => cellAverage_energy_le π (u i) (hu i))
    _ = _ := by simp [nsmul_eq_mul]

/-- An increment for one member of a family is an increment for the entire family. -/
theorem familyProjectionEnergy_increment {I : Type*} [Fintype I]
    (π : X → Y) (ρ : X → Z) (u : I → X → ℝ) (i : I) (d : ℝ)
    (href : ∀ x y, ρ x = ρ y → π x = π y)
    (hi : (∑ x, cellAverage π (u i) x ^ 2) + d < ∑ x, cellAverage ρ (u i) x ^ 2) :
    familyProjectionEnergy π u + d < familyProjectionEnergy ρ u := by
  let e : I → ℝ := fun j => (∑ x, cellAverage ρ (u j) x ^ 2) -
    ∑ x, cellAverage π (u j) x ^ 2
  have he : ∀ j, 0 ≤ e j := by
    intro j
    dsimp [e]
    rw [cellAverage_refine_energy π ρ (u j) href, add_sub_cancel_left]
    exact Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hei : d < e i := by dsimp [e]; linarith
  have hs : e i ≤ ∑ j, e j :=
    Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ i)
  have h := hei.trans_le hs
  dsimp [e] at h
  rw [Finset.sum_sub_distrib] at h
  unfold familyProjectionEnergy
  linarith

/-- Abstract bounded refinement. Each failed test permits adjoining one index
and increasing a bounded energy by at least step. The conclusion tracks the
number of indices actually selected, not the size of the ambient alphabet. -/
theorem bounded_energy_refinement {I : Type*} (E : Finset I → ℝ)
    (Good : Finset I → Prop) (cap step : ℝ)
    (hcap : ∀ S, E S ≤ cap)
    (hnext : ∀ S, ¬ Good S → ∃ i : I, E S + step ≤ E (insert i S))
    (n : ℕ) (S : Finset I) (hfuel : cap < E S + (n : ℝ) * step) :
    ∃ T : Finset I, Good T ∧ S ⊆ T ∧ T.card ≤ S.card + n := by
  induction n generalizing S with
  | zero =>
      simp at hfuel
      exact False.elim ((not_lt_of_ge (hcap S)) hfuel)
  | succ n ih =>
      by_cases hg : Good S
      · exact ⟨S, hg, Finset.Subset.rfl, by omega⟩
      · obtain ⟨i, hi⟩ := hnext S hg
        have hfuel' : cap < E (insert i S) + (n : ℝ) * step := by
          push_cast at hfuel
          nlinarith [hi]
        obtain ⟨T, hT, hsub, hcard⟩ := ih (insert i S) hfuel'
        have hcard' : (insert i S).card ≤ S.card + 1 :=
          Finset.card_insert_le _ _
        exact ⟨T, hT, (Finset.subset_insert i S).trans hsub, by omega⟩

end
end Nice11
