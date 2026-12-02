import Nice11.GreedyFourier

/-! Stage 5A: finite partition averages and regularized residuals. -/

open scoped BigOperators

namespace Nice11

noncomputable section
open Classical

variable {X Y Z : Type*} [Fintype X]

/-- The cell containing x, specified by a labeling map. Empty cells need not be represented. -/
def partitionCell (π : X → Y) (x : X) : Finset X :=
  Finset.univ.filter (fun y => π y = π x)

def cellAverage (π : X → Y) (u : X → ℝ) (x : X) : ℝ :=
  (∑ y ∈ partitionCell π x, u y) / ((partitionCell π x).card : ℝ)

def CellConstant (π : X → Y) (g : X → ℝ) : Prop :=
  ∀ x y, π x = π y → g x = g y

theorem partitionCell_mem (π : X → Y) (x y : X) :
    y ∈ partitionCell π x ↔ π y = π x := by
  simp [partitionCell]

theorem partitionCell_pos (π : X → Y) (x : X) :
    0 < (partitionCell π x).card := by
  apply Finset.card_pos.mpr
  exact ⟨x, (partitionCell_mem π x x).mpr rfl⟩

theorem partitionCell_eq (π : X → Y) (x y : X) (h : π x = π y) :
    partitionCell π x = partitionCell π y := by
  ext z
  simp only [partitionCell_mem, h]

theorem cellAverage_constant (π : X → Y) (u : X → ℝ) :
    CellConstant π (cellAverage π u) := by
  intro x y h
  unfold cellAverage
  rw [partitionCell_eq π x y h]

theorem cellAverage_bounds (π : X → Y) (u : X → ℝ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (x : X) :
    0 ≤ cellAverage π u x ∧ cellAverage π u x ≤ 1 := by
  have hm : 0 < ((partitionCell π x).card : ℝ) := by
    exact_mod_cast partitionCell_pos π x
  unfold cellAverage
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun y _ => (hu y).1)) hm.le
  · apply (div_le_iff₀ hm).2
    rw [one_mul]
    calc
      _ ≤ ∑ y ∈ partitionCell π x, (1 : ℝ) :=
        Finset.sum_le_sum (fun y _ => (hu y).2)
      _ = _ := by simp

/-- Averaging leaves every pairing with a cell-constant test unchanged. -/
theorem cellAverage_pairing (π : X → Y) (u g : X → ℝ)
    (hg : CellConstant π g) :
    (∑ x, cellAverage π u x * g x) = ∑ x, u x * g x := by
  calc
    _ = ∑ x : X, ∑ y : X,
        if π y = π x then u y * (g x / ((partitionCell π x).card : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      change (∑ y ∈ partitionCell π x, u y) / ((partitionCell π x).card : ℝ) * g x =
        ∑ y ∈ partitionCell π x, u y * (g x / ((partitionCell π x).card : ℝ))
      rw [← Finset.sum_mul]
      ring
    _ = ∑ y : X, ∑ x : X,
        if π y = π x then u y * (g x / ((partitionCell π x).card : ℝ)) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ y : X, ∑ x ∈ partitionCell π y,
        u y * (g y / ((partitionCell π y).card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [show partitionCell π y = Finset.univ.filter (fun x => π x = π y) from rfl,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : π y = π x
      · simp only [if_pos h, if_pos h.symm, hg x y h.symm,
          partitionCell_eq π x y h.symm] <;> rfl
      · simp only [if_neg h, if_neg (Ne.symm h)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have hm : ((partitionCell π y).card : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (partitionCell_pos π y))
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
      <;> ring

theorem cellAverage_energy_le (π : X → Y) (u : X → ℝ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    (∑ x, cellAverage π u x ^ 2) ≤ (Fintype.card X : ℝ) := by
  calc
    _ ≤ ∑ x : X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      have h := cellAverage_bounds π u hu x
      nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
    _ = _ := by simp

/-- A finer labeling has at least as much projection energy. -/
theorem cellAverage_refine_energy (π : X → Y) (ρ : X → Z) (u : X → ℝ)
    (href : ∀ x y, ρ x = ρ y → π x = π y) :
    (∑ x, cellAverage ρ u x ^ 2) =
      (∑ x, cellAverage π u x ^ 2) +
        ∑ x, (cellAverage ρ u x - cellAverage π u x) ^ 2 := by
  apply projection_energy
  have hπ := cellAverage_constant π u
  have hρ : CellConstant ρ (cellAverage π u) :=
    fun x y h => hπ x y (href x y h)
  have h1 := cellAverage_pairing ρ u (cellAverage π u) hρ
  have h2 := cellAverage_pairing π u (cellAverage π u) hπ
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ x, cellAverage π u x * cellAverage ρ u x) =
      ∑ x, cellAverage ρ u x * cellAverage π u x by
        apply Finset.sum_congr rfl; intro x _; ring,
      h1, show (∑ x, cellAverage π u x * cellAverage π u x) =
        ∑ x, u x * cellAverage π u x from h2, sub_self]

def partitionResidual (π : X → Y) (u : X → ℝ) (δ : ℝ) (x : X) : ℝ :=
  (u x - cellAverage π u x) / (cellAverage π u x + δ)

def partitionWeight (π : X → Y) (u : X → ℝ) (δ : ℝ) (x : X) : ℝ :=
  u x / (cellAverage π u x + δ)

theorem partitionResidual_sum_zero (π : X → Y) (u : X → ℝ) (δ : ℝ) :
    (∑ x, partitionResidual π u δ x) = 0 := by
  let g : X → ℝ := fun x => (cellAverage π u x + δ)⁻¹
  have hg : CellConstant π g := by
    intro x y h
    dsimp [g]
    rw [cellAverage_constant π u x y h]
  have h := cellAverage_pairing π u g hg
  change (∑ x, (u x - cellAverage π u x) / (cellAverage π u x + δ)) = 0
  simp only [div_eq_mul_inv, sub_mul, Finset.sum_sub_distrib]
  change (∑ x, u x * g x) - (∑ x, cellAverage π u x * g x) = 0
  rw [h, sub_self]

theorem partitionResidual_abs_le (π : X → Y) (u : X → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (x : X) :
    |partitionResidual π u δ x| ≤ 1 / δ := by
  have hq := cellAverage_bounds π u hu x
  have hd : 0 < cellAverage π u x + δ := by linarith [hq.1]
  have ha : |u x - cellAverage π u x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hu x).1, (hu x).2, hq.1, hq.2]
  unfold partitionResidual
  rw [abs_div, abs_of_pos hd]
  apply (div_le_div_iff₀ hd hδ).2
  nlinarith [mul_le_mul_of_nonneg_right ha hδ.le, hq.1]

theorem partitionWeight_bounds (π : X → Y) (u : X → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (x : X) :
    0 ≤ partitionWeight π u δ x ∧ partitionWeight π u δ x ≤ 1 / δ ∧
      partitionWeight π u δ x ≤ 1 + partitionResidual π u δ x := by
  have hq := cellAverage_bounds π u hu x
  have hd : 0 < cellAverage π u x + δ := by linarith [hq.1]
  unfold partitionWeight partitionResidual
  refine ⟨div_nonneg (hu x).1 hd.le, ?_, ?_⟩
  · apply (div_le_div_iff₀ hd hδ).2
    nlinarith [mul_le_mul_of_nonneg_right (hu x).2 hδ.le, hq.1]
  · have h : u x / (cellAverage π u x + δ) -
          (u x - cellAverage π u x) / (cellAverage π u x + δ) ≤ 1 := by
      rw [← sub_div]
      apply (div_le_iff₀ hd).2
      linarith [hq.1]
    linarith

end
end Nice11
