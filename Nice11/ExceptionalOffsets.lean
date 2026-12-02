import Nice11.RarePaths

/-! Stage 7B: Fourier exceptional offsets and their uniform root-path probability. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 3000000

variable {p : ℕ} [NeZero p] {Y : Type*}

/-- Complex-valued residual, with the same normalization as Stage 4A. -/
def offsetResidual (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (x : ZMod p) : ℂ :=
  (partitionResidual π (availableDigit p r j) δ x : ℂ)

def offsetRegular (π : ZMod p → Y) (r j : ℕ) (δ ε : ℝ) : Prop :=
  ∀ a : ZMod p, a ≠ 0 → ‖fourierCoeff (offsetResidual π r j δ) a‖ ≤ ε

def offsetCorrelation (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (c : ZMod p) : ℂ :=
  affineCorrelation 3 (offsetResidual π r j δ) (offsetResidual π r j δ) c

theorem offsetResidual_zero (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) :
    fourierCoeff (offsetResidual π r j δ) 0 = 0 := by
  rw [fourierCoeff_zero]
  have h : (∑ x : ZMod p, offsetResidual π r j δ x) = 0 := by
    unfold offsetResidual
    exact_mod_cast partitionResidual_sum_zero π (availableDigit p r j) δ
  rw [h, zero_div]

theorem offsetResidual_norm (π : ZMod p → Y) (r j : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (x : ZMod p) : ‖offsetResidual π r j δ x‖ ≤ 1 / δ := by
  simpa only [offsetResidual, Complex.norm_real, Real.norm_eq_abs] using
    partitionResidual_abs_le π (availableDigit p r j) δ hδ (availableDigit_bounds p r j) x

theorem offsetCorrelation_energy_bound (π : ZMod p → Y) (r j : ℕ) (δ ε : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hreg : offsetRegular π r j δ ε) :
    (∑ c : ZMod p, ‖offsetCorrelation π r j δ c‖ ^ 2) / (p : ℝ) ≤ ε ^ 2 / δ ^ 2 := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(3 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by simpa using h
    have hm := nat_mod_eq_of_zmod_eq p 3 0 h'
    rw [Nat.mod_eq_of_lt (show 3 < p by omega), Nat.zero_mod] at hm
    omega
  have h := affineCorrelation_energy_bound (3 : ZMod p) (offsetResidual π r j δ)
    (offsetResidual π r j δ) ε h3 hε hp (offsetResidual_zero π r j δ) hreg
  have hR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hnorm : (∑ x : ZMod p, ‖offsetResidual π r j δ x‖ ^ 2) / (p : ℝ) ≤ (1 / δ) ^ 2 := by
    apply (div_le_iff₀ hR).2
    calc
      _ ≤ ∑ _x : ZMod p, (1 / δ) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        have hh := offsetResidual_norm π r j δ hδ x
        simpa only [pow_two] using mul_le_mul hh hh (norm_nonneg _) (by positivity : 0 ≤ 1 / δ)
      _ = _ := by simp [nsmul_eq_mul, ZMod.card, mul_comm]
  unfold offsetCorrelation
  calc
    _ ≤ _ := h
    _ ≤ ε ^ 2 * (1 / δ) ^ 2 := mul_le_mul_of_nonneg_left hnorm (sq_nonneg ε)
    _ = ε ^ 2 / δ ^ 2 := by rw [div_pow, one_pow]; ring

/-- The large-correlation set is selected from the OLD residual. -/
def exceptionalOffsetSet (π : ZMod p → Y) (r j : ℕ) (δ η : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter (fun c => η < ‖offsetCorrelation π r j δ c‖)

theorem exceptionalOffset_card_bound (π : ZMod p → Y) (r j : ℕ) (δ ε η : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hreg : offsetRegular π r j δ ε) :
    ((exceptionalOffsetSet π r j δ η).card : ℝ) / (p : ℝ) ≤ ε ^ 2 / (δ ^ 2 * η ^ 2) := by
  have hR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hη2 : 0 < η ^ 2 := by positivity
  have h := largeValue_card_sq (offsetCorrelation π r j δ) η hη
  change ((exceptionalOffsetSet π r j δ η).card : ℝ) * η ^ 2 ≤ _ at h
  have he := (div_le_iff₀ hR).1 (offsetCorrelation_energy_bound π r j δ ε hp hp8 hδ hε hreg)
  calc
    _ = (((exceptionalOffsetSet π r j δ η).card : ℝ) * η ^ 2 / (p : ℝ)) / η ^ 2 := by
      field_simp [hR.ne', hη.ne'] <;> ring
    _ ≤ (ε ^ 2 / δ ^ 2) / η ^ 2 := by
      apply div_le_div_of_nonneg_right _ hη2.le
      exact (div_le_iff₀ hR).2 (h.trans he)
    _ = _ := by rw [div_div]

/-- Sum the already verified four-preimage bound over an arbitrary offset set. -/
theorem offset_set_preimage_card (p r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n + 2)) (D : Finset (ZMod p)) :
    (Finset.univ.filter (fun t : Fin p =>
      offset p (r + t.val * p ^ (n + 2)) (n + 3) ∈ D)).card ≤ 4 * D.card := by
  let f : Fin p → ZMod p := fun t => offset p (r + t.val * p ^ (n + 2)) (n + 3)
  let A := Finset.univ.filter (fun t : Fin p => f t ∈ D)
  change A.card ≤ _
  have hm : ∀ t ∈ A, f t ∈ D := by
    intro t ht
    change t ∈ Finset.univ.filter (fun t : Fin p => f t ∈ D) at ht
    exact (Finset.mem_filter.mp ht).2
  have hsum : (∑ c ∈ D, (A.filter (fun t => f t = c)).card) = A.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
      (Finset.sum_fiberwise_of_maps_to hm (fun _ : Fin p => (1 : ℕ)))
  calc
    _ = ∑ c ∈ D, (A.filter (fun t => f t = c)).card := hsum.symm
    _ ≤ ∑ _c ∈ D, (4 : ℕ) := by
      apply Finset.sum_le_sum
      intro c _
      exact restricted_offset_bound p r n hp hp8 hr hv c A
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- Row m+1 has parent depth m+2; it marks the offset at depth m+3.
    Invalid or nonregular old prefixes and the initial row are unmarked. -/
def exceptionalRows (π : ZMod p → Y) (δ ε η : ℝ) : BadRows p
  | 0, _ => ∅
  | m + 1, r =>
      if valid p r.val (m + 2) ∧ offsetRegular π r.val (m + 2) δ ε then
        Finset.univ.filter (fun t : Fin p =>
          offset p (r.val + t.val * p ^ (m + 2)) (m + 3) ∈
            exceptionalOffsetSet π r.val (m + 2) δ η)
      else ∅

theorem exceptionalRows_mass (π : ZMod p → Y) (δ ε η : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
    (n : ℕ) (r : Root p (n + 1)) :
    ((exceptionalRows π δ ε η n r).card : ℝ) / (p : ℝ) ≤ 4 * (ε ^ 2 / (δ ^ 2 * η ^ 2)) := by
  cases n with
  | zero =>
      simp only [exceptionalRows, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  | succ m =>
      by_cases hh : valid p r.val (m + 2) ∧ offsetRegular π r.val (m + 2) δ ε
      · simp only [exceptionalRows, if_pos hh]
        have hr := ((mem_admissible_iff p (m + 2) r.val).1 r.property).2
        have hc := offset_set_preimage_card p r.val m hp hp8 hr hh.1
          (exceptionalOffsetSet π r.val (m + 2) δ η)
        have hcR : ((Finset.univ.filter (fun t : Fin p =>
            offset p (r.val + t.val * p ^ (m + 2)) (m + 3) ∈
              exceptionalOffsetSet π r.val (m + 2) δ η)).card : ℝ) ≤
            4 * ((exceptionalOffsetSet π r.val (m + 2) δ η).card : ℝ) := by exact_mod_cast hc
        calc
          _ ≤ (4 * ((exceptionalOffsetSet π r.val (m + 2) δ η).card : ℝ)) / (p : ℝ) :=
            div_le_div_of_nonneg_right hcR (Nat.cast_nonneg p)
          _ = 4 * (((exceptionalOffsetSet π r.val (m + 2) δ η).card : ℝ) / (p : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (exceptionalOffset_card_bound π r.val (m + 2) δ ε η hp hp8 hδ hε hη hh.2) (by norm_num)
      · simp only [exceptionalRows, if_neg hh, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity

/-- On a valid regular parent, an unmarked edge has small old-residual correlation. -/
theorem exceptionalRows_unmarked (π : ZMod p → Y) (δ ε η : ℝ) (m : ℕ)
    (r : Root p (m + 2)) (t : Fin p)
    (hv : valid p r.val (m + 2)) (hreg : offsetRegular π r.val (m + 2) δ ε)
    (ht : t ∉ exceptionalRows π δ ε η (m + 1) r) :
    ‖offsetCorrelation π r.val (m + 2) δ
      (offset p (r.val + t.val * p ^ (m + 2)) (m + 3))‖ ≤ η := by
  apply le_of_not_gt
  intro h
  apply ht
  simp only [exceptionalRows, if_pos (And.intro hv hreg), exceptionalOffsetSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- The tail estimate is unconditional: invalid paths are not conditioned away. -/
theorem exceptionalRows_tail (π : ZMod p → Y) (δ ε η ν : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hbound : 4 * (ε ^ 2 / (δ ^ 2 * η ^ 2)) ≤ ν)
    (n h : ℕ) :
    (∑ r : Root p (n + 1), if h ≤ badPathCount p (by omega) (exceptionalRows π δ ε η) n r
      then 1 / (p : ℝ) ^ n else 0) ≤ (2 : ℝ) ^ n * ν ^ h := by
  exact uniform_badPath_tail_simple p (by omega) (exceptionalRows π δ ε η) ν hν hν1
    (fun j r => (exceptionalRows_mass π δ ε η hp hp8 hδ hε hη j r).trans hbound) n h

end
end Nice11
