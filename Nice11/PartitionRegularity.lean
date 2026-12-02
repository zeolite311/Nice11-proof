import Nice11.PartitionEnergy

/-! Stage 5D1: finite character nets and regularity for a finite family of functions. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-- A finite net in the complex unit disk, independent of the digit alphabet. -/
theorem finiteCharacterNet (η : ℝ) (hη : 0 < η) :
    ∃ C : Finset ℂ, (∀ z ∈ C, ‖z‖ ≤ 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w : ↥C, ‖z - (w : ℂ)‖ ≤ η := by
  obtain ⟨t, ht, hfin, hcover⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls hη
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro z hz
    have hzt : z ∈ t := by simpa using hz
    have hzball := ht hzt
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzball
  · intro z hz
    have hzball : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hc := hcover hzball
    simp only [Set.mem_iUnion] at hc
    obtain ⟨w, hw, hdist⟩ := hc
    have hmem : w ∈ hfin.toFinset := by simpa using hw
    refine ⟨⟨w, hmem⟩, ?_⟩
    have hd : dist z w < η := hdist
    simpa only [dist_eq_norm] using hd.le

/-- The partition label is the tuple of tests indexed by selected frequencies. -/
def selectedPartition {X A B : Type*} (q : A → X → B) (S : Finset A)
    (x : X) : ↥S → B := fun a => q a.val x

theorem selectedPartition_refines {X A B : Type*} (q : A → X → B)
    (S T : Finset A) (hST : S ⊆ T) (x y : X)
    (h : selectedPartition q T x = selectedPartition q T y) :
    selectedPartition q S x = selectedPartition q S y := by
  funext a
  exact congrFun h ⟨a.val, hST a.property⟩

theorem selectedPartition_test {X A B : Type*} (q : A → X → B)
    (S : Finset A) (a : A) (ha : a ∈ S) (x y : X)
    (h : selectedPartition q S x = selectedPartition q S y) : q a x = q a y := by
  exact congrFun h ⟨a, ha⟩

/-- The entire label space has size |B|^|S|, so the number of nonempty cells is no larger. -/
theorem selectedPartition_card {X A B : Type*} [Fintype X] [Fintype B]
    (q : A → X → B) (S : Finset A) :
    (Finset.univ.image (selectedPartition q S)).card ≤ (Fintype.card B) ^ S.card := by
  calc
    _ ≤ Fintype.card (↥S → B) := Finset.card_le_univ _
    _ = _ := by simp only [Fintype.card_fun, Fintype.card_coe]

variable {p : ℕ} [NeZero p]

/-- Choose approximations to every character from a fixed net. -/
theorem character_quantization (C : Finset ℂ) (η : ℝ)
    (hnet : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w : ↥C, ‖z - (w : ℂ)‖ ≤ η) :
    ∃ q : ZMod p → ZMod p → ↥C,
      ∀ a x, ‖ZMod.stdAddChar (-(x * a)) - (q a x : ℂ)‖ ≤ η := by
  have h (a x : ZMod p) := hnet (ZMod.stdAddChar (-(x * a)))
    (le_of_eq (char_norm_one (-(x * a))))
  choose q hq using h
  exact ⟨q, hq⟩

/-- If a residual Fourier coefficient exceeds ε/2, the approximating test has
unnormalized pairing larger than p ε/4. -/
theorem large_quantized_pairing {Y : Type*} (π : ZMod p → Y) (u : ZMod p → ℝ)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (a : ZMod p) (g : ZMod p → ℂ)
    (hg : ∀ x, ‖ZMod.stdAddChar (-(x * a)) - g x‖ ≤ ε * δ / 4)
    (hlarge : ε / 2 < ‖fourierCoeff (fun x => (partitionResidual π u δ x : ℂ)) a‖) :
    (p : ℝ) * (ε / 4) < ‖∑ x, g x * (partitionResidual π u δ x : ℂ)‖ := by
  let A := fourierCoeff (fun x => (partitionResidual π u δ x : ℂ)) a
  let B := (∑ x, g x * (partitionResidual π u δ x : ℂ)) / (p : ℂ)
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h := residual_test_approx π u δ (ε * δ / 4) hδ (by positivity) hu
    (fun x => ZMod.stdAddChar (-(x * a))) g hg
  have hdiv : ε * δ / 4 / δ = ε / 4 := by
    field_simp [hδ.ne'] <;> ring
  rw [hdiv] at h
  have hab : ‖A - B‖ ≤ ε / 4 := by
    simpa only [A, B, fourierCoeff_formula] using h
  have htri : ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
    calc
      _ = ‖A - B + B‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  change ε / 2 < ‖A‖ at hlarge
  have hb : ε / 4 < ‖B‖ := by linarith only [hab, htri, hlarge]
  dsimp [B] at hb
  rw [norm_div, Complex.norm_natCast] at hb
  have hb' := (lt_div_iff₀ hp).mp hb
  simpa only [mul_comm] using hb'

/-- Simultaneous regularity for a finite family, with an explicit frequency budget.
The test net q is chosen before the family u. -/
theorem finite_family_fourier_regular {I B : Type*} [Fintype I]
    (q : ZMod p → ZMod p → B) (v : B → ℂ) (u : I → ZMod p → ℝ)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hu : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hq : ∀ a x, ‖ZMod.stdAddChar (-(x * a)) - v (q a x)‖ ≤ ε * δ / 4)
    (hv : ∀ b, ‖v b‖ ≤ 2)
    (n : ℕ) (hbudget : (Fintype.card I : ℝ) < (n : ℝ) * (ε * δ / 8) ^ 2) :
    ∃ S : Finset (ZMod p), S.card ≤ n ∧
      ∀ i a, ‖fourierCoeff (fun x => (partitionResidual (selectedPartition q S)
        (u i) δ x : ℂ)) a‖ ≤ ε / 2 := by
  let κ : ℝ := ε * δ / 8
  let E : Finset (ZMod p) → ℝ := fun S => familyProjectionEnergy (selectedPartition q S) u
  let Good : Finset (ZMod p) → Prop := fun S => ∀ i a,
    ‖fourierCoeff (fun x => (partitionResidual (selectedPartition q S) (u i) δ x : ℂ)) a‖ ≤ ε / 2
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcap : ∀ S, E S ≤ (Fintype.card I : ℝ) * (p : ℝ) := by
    intro S
    simpa only [E, ZMod.card] using familyProjectionEnergy_le (selectedPartition q S) u hu
  have hnext : ∀ S, ¬ Good S → ∃ a : ZMod p,
      E S + (p : ℝ) * κ ^ 2 ≤ E (insert a S) := by
    intro S hS
    change ¬ (∀ i a, ‖fourierCoeff (fun x => (partitionResidual
      (selectedPartition q S) (u i) δ x : ℂ)) a‖ ≤ ε / 2) at hS
    push_neg at hS
    obtain ⟨i, a, ha⟩ := hS
    let π := selectedPartition q S
    let ρ := selectedPartition q (insert a S)
    let g : ZMod p → ℂ := fun x => v (q a x)
    have href : ∀ x y, ρ x = ρ y → π x = π y := by
      intro x y h
      exact selectedPartition_refines q S (insert a S) (Finset.subset_insert a S) x y h
    have hg : ∀ x y, ρ x = ρ y → g x = g y := by
      intro x y h
      exact congrArg v (selectedPartition_test q (insert a S) a (Finset.mem_insert_self _ _) x y h)
    have hlarge := large_quantized_pairing π (u i) δ ε hδ hε (hu i) a g (hq a) ha
    have hN : 0 < (Fintype.card (ZMod p) : ℝ) := by simpa only [ZMod.card] using hp
    have hscale : (2 / δ) * ((Fintype.card (ZMod p) : ℝ) * κ) = (p : ℝ) * (ε / 4) := by
      simp only [ZMod.card, κ]
      field_simp [hδ.ne']
      <;> ring
    have hi := residual_refine_energy_increment π ρ (u i) g δ 2 κ hδ (by norm_num)
      hκ hN (hu i) href hg (fun x => hv (q a x)) (by rw [hscale]; exact hlarge)
    have hj := familyProjectionEnergy_increment π ρ u i
      ((Fintype.card (ZMod p) : ℝ) * κ ^ 2) href hi
    exact ⟨a, by simpa only [E, π, ρ, ZMod.card] using hj.le⟩
  have h0 : 0 ≤ E ∅ := familyProjectionEnergy_nonneg (selectedPartition q ∅) u
  have hb : (Fintype.card I : ℝ) * (p : ℝ) < (n : ℝ) * κ ^ 2 * (p : ℝ) :=
    mul_lt_mul_of_pos_right hbudget hp
  have hfuel : (Fintype.card I : ℝ) * (p : ℝ) < E ∅ + (n : ℝ) * ((p : ℝ) * κ ^ 2) := by
    nlinarith only [hb, h0]
  have hdec : ZMod.decidableEq p =
      (fun a b : ZMod p => Classical.propDecidable (a = b)) := by
    funext a b
    exact Subsingleton.elim _ _
  have hnext' := hnext
  rw [hdec] at hnext'
  obtain ⟨S, hS, _, hc⟩ := bounded_energy_refinement E Good
    ((Fintype.card I : ℝ) * (p : ℝ)) ((p : ℝ) * κ ^ 2) hcap hnext' n ∅ hfuel
  exact ⟨S, by simpa using hc, hS⟩

/-- Regularity at sampled functions transfers to every function within the stated L1 radius. -/
theorem regularity_from_samples {I J B : Type*}
    (q : ZMod p → ZMod p → B) (S : Finset (ZMod p))
    (u : J → ZMod p → ℝ) (v : I → ZMod p → ℝ)
    (δ ε : ℝ) (hδ : 0 < δ)
    (hu : ∀ j x, 0 ≤ u j x ∧ u j x ≤ 1) (hv : ∀ i x, 0 ≤ v i x ∧ v i x ≤ 1)
    (hreg : ∀ i a, ‖fourierCoeff (fun x => (partitionResidual (selectedPartition q S)
      (v i) δ x : ℂ)) a‖ ≤ ε / 2)
    (hclose : ∀ j, ∃ i, (2 / δ + 1 / δ ^ 2) * (∑ x, |u j x - v i x|) / (p : ℝ) ≤ ε / 2) :
    ∀ j a, ‖fourierCoeff (fun x => (partitionResidual (selectedPartition q S) (u j) δ x : ℂ)) a‖ ≤ ε := by
  intro j a
  obtain ⟨i, hi⟩ := hclose j
  let A := fourierCoeff (fun x => (partitionResidual (selectedPartition q S) (u j) δ x : ℂ)) a
  let B' := fourierCoeff (fun x => (partitionResidual (selectedPartition q S) (v i) δ x : ℂ)) a
  have hdiff : ‖A - B'‖ ≤ ε / 2 :=
    (partitionResidual_fourier_stability (selectedPartition q S) (u j) (v i) δ hδ (hu j) (hv i) a).trans hi
  change ‖A‖ ≤ ε
  calc
    _ = ‖A - B' + B'‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - B'‖ + ‖B'‖ := norm_add_le _ _
    _ ≤ ε := by have hh := hreg i a; change ‖B'‖ ≤ ε / 2 at hh; linarith only [hdiff, hh]

end
end Nice11
