import Nice11.WeightedNormalizers

/-! Stage 8B: exact weighted transitions on the root tree. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 3000000

variable {p : ℕ} [NeZero p] {Y : Type*}

/-- Denominator of the two available-label weights at a root extension. -/
def pairDenominator (π : ZMod p → Y) (δ : ℝ) : StepWeight p := fun n r t =>
  (cellAverage π (availableDigit p r.val (n+1)) (nextSquare p r.val t.val (n+1)) + δ) *
  (cellAverage π (availableDigit p r.val (n+1)) (nextCube p r.val t.val (n+1)) + δ)

theorem pairDenominator_pos (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (r : Root p (n+1)) (t : Fin p) : 0 < pairDenominator π δ n r t := by
  unfold pairDenominator
  apply mul_pos
  · have h := (cellAverage_bounds π (availableDigit p r.val (n+1))
      (availableDigit_bounds p r.val (n+1)) (nextSquare p r.val t.val (n+1))).1
    linarith
  · have h := (cellAverage_bounds π (availableDigit p r.val (n+1))
      (availableDigit_bounds p r.val (n+1)) (nextCube p r.val t.val (n+1))).1
    linarith

def rawWeightedEdge (π : ZMod p → Y) (δ : ℝ) : StepWeight p :=
  fun n r t => survivalEdge p n r t / pairDenominator π δ n r t

def treeNormalizer (π : ZMod p → Y) (δ : ℝ) (n : ℕ) (r : Root p (n+1)) : ℝ :=
  ∑ t : Fin p, rawWeightedEdge π δ n r t

def normalizedWeightedEdge (π : ZMod p → Y) (δ : ℝ) : StepWeight p :=
  fun n r t => rawWeightedEdge π δ n r t / treeNormalizer π δ n r

theorem rawWeightedEdge_nonneg (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (r : Root p (n+1)) (t : Fin p) : 0 ≤ rawWeightedEdge π δ n r t := by
  unfold rawWeightedEdge
  apply div_nonneg _ (pairDenominator_pos π δ hδ n r t).le
  unfold survivalEdge
  split <;> positivity

theorem treeNormalizer_nonneg (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (r : Root p (n+1)) : 0 ≤ treeNormalizer π δ n r := by
  exact Finset.sum_nonneg (fun t _ => rawWeightedEdge_nonneg π δ hδ n r t)

/-- Valid rows reindex exactly by the affine square/cube pair. -/
theorem rawWeightedEdge_label (π : ZMod p → Y) (δ : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (n : ℕ) (r : Root p (n+1))
    (hv : valid p r.val (n+1)) (t : Fin p) :
    rawWeightedEdge π δ n r t =
      weightedLabelTerm π r.val (n+1) δ (offset p r.val (n+1))
        (nextSquare p r.val t.val (n+1)) / (p : ℝ) := by
  have hr := ((mem_admissible_iff p (n+1) r.val).1 r.property).2
  let y := nextSquare p r.val t.val (n+1)
  let z := nextCube p r.val t.val (n+1)
  have hz : z = 3 * y + offset p r.val (n+1) :=
    affine_digit_pair p r.val t.val (n+1) hp.pos (by omega) hr
  have ht : t ∈ successfulDigits p r.val (n+1) ↔
      y ∉ usedLabels p r.val (n+1) ∧ z ∉ usedLabels p r.val (n+1) ∧ y ≠ z := by
    rw [mem_successfulDigits, valid_child_iff p r.val t.val (n+1) hp.pos]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  unfold rawWeightedEdge survivalEdge pairDenominator weightedLabelTerm
  change (if t ∈ successfulDigits p r.val (n+1) then 1 / (p : ℝ) else 0) /
      ((cellAverage π (availableDigit p r.val (n+1)) y + δ) *
        (cellAverage π (availableDigit p r.val (n+1)) z + δ)) =
    (if y = 3*y + offset p r.val (n+1) then 0 else
      partitionWeight π (availableDigit p r.val (n+1)) δ y *
      partitionWeight π (availableDigit p r.val (n+1)) δ (3*y + offset p r.val (n+1))) / (p : ℝ)
  rw [← hz]
  by_cases hyz : y = z
  · have hn : t ∉ successfulDigits p r.val (n+1) := fun h => (ht.mp h).2.2 hyz
    simp [hyz, hn]
  · by_cases hy : y ∈ usedLabels p r.val (n+1)
    · have hn : t ∉ successfulDigits p r.val (n+1) := fun h => (ht.mp h).1 hy
      simp [hyz, hn, partitionWeight, availableDigit, hy]
    · by_cases hz' : z ∈ usedLabels p r.val (n+1)
      · have hn : t ∉ successfulDigits p r.val (n+1) := fun h => (ht.mp h).2.1 hz'
        simp [hyz, hn, partitionWeight, availableDigit, hz']
      · have hs := ht.mpr ⟨hy, hz', hyz⟩
        simp only [if_pos hs, if_neg hyz, partitionWeight, availableDigit, if_neg hy, if_neg hz']
        rw [div_mul_div_comm, one_mul, div_div, div_div]
        congr 1 <;> ring

theorem treeNormalizer_eq_affine (π : ZMod p → Y) (δ : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (n : ℕ) (r : Root p (n+1))
    (hv : valid p r.val (n+1)) :
    treeNormalizer π δ n r = weightedNormalizer π r.val (n+1) δ (offset p r.val (n+1)) := by
  have hr := ((mem_admissible_iff p (n+1) r.val).1 r.property).2
  unfold treeNormalizer weightedNormalizer
  simp only [rawWeightedEdge_label π δ hp hp8 n r hv, ← Finset.sum_div]
  congr 1
  exact Fintype.sum_equiv (squareNextEquiv p r.val (n+1) hp hp8 (by omega) hr)
    (fun t => weightedLabelTerm π r.val (n+1) δ (offset p r.val (n+1)) (nextSquare p r.val t.val (n+1)))
    (weightedLabelTerm π r.val (n+1) δ (offset p r.val (n+1))) (fun _ => rfl)

theorem normalizedWeightedEdge_nonneg (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (r : Root p (n+1)) (t : Fin p) : 0 ≤ normalizedWeightedEdge π δ n r t := by
  exact div_nonneg (rawWeightedEdge_nonneg π δ hδ n r t) (treeNormalizer_nonneg π δ hδ n r)

theorem normalizedWeightedEdge_row (π : ZMod p → Y) (δ : ℝ)
    (n : ℕ) (r : Root p (n+1)) : (∑ t : Fin p, normalizedWeightedEdge π δ n r t) ≤ 1 := by
  unfold normalizedWeightedEdge
  rw [← Finset.sum_div]
  change treeNormalizer π δ n r / treeNormalizer π δ n r ≤ 1
  by_cases h : treeNormalizer π δ n r = 0
  · simp [h]
  · rw [div_self h]

theorem treeNormalizer_pos_of_success (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (r : Root p (n+1)) (t : Fin p) (ht : t ∈ successfulDigits p r.val (n+1)) :
    0 < treeNormalizer π δ n r := by
  have hraw : 0 < rawWeightedEdge π δ n r t := by
    unfold rawWeightedEdge survivalEdge
    rw [if_pos ht]
    have hpR : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    exact div_pos (one_div_pos.mpr hpR) (pairDenominator_pos π δ hδ n r t)
  exact hraw.trans_le (Finset.single_le_sum (fun x _ => rawWeightedEdge_nonneg π δ hδ n r x)
    (Finset.mem_univ t))

/-- Exact local change of measure; zero-normalizer rows are included. -/
theorem normalizedWeightedEdge_factor (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (r : Root p (n+1)) (t : Fin p) :
    survivalEdge p n r t = normalizedWeightedEdge π δ n r t *
      (pairDenominator π δ n r t * treeNormalizer π δ n r) := by
  by_cases ht : t ∈ successfulDigits p r.val (n+1)
  · have hd := (pairDenominator_pos π δ hδ n r t).ne'
    have hz := (treeNormalizer_pos_of_success π δ hδ n r t ht).ne'
    unfold normalizedWeightedEdge rawWeightedEdge
    field_simp [hd, hz]
  · simp [normalizedWeightedEdge, rawWeightedEdge, survivalEdge, ht]

theorem normalizedWeighted_path_mass (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (hp8 : 8 < p) (n : ℕ) :
    (∑ r : Root p (n+1), pathWeight p (by omega) (normalizedWeightedEdge π δ) n r) ≤ 1 := by
  exact pathWeight_total_le_one p (by omega) (normalizedWeightedEdge π δ)
    (normalizedWeightedEdge_nonneg π δ hδ) (normalizedWeightedEdge_row π δ) n

/-- The frozen survival probability is a weighted sum under the new substochastic law. -/
theorem probability_eq_normalizedWeighted_sum (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (hp8 : 8 < p) (n : ℕ) :
    probability p (n+1) = ∑ r : Root p (n+1),
      pathWeight p (by omega) (normalizedWeightedEdge π δ) n r *
      (pathWeight p (by omega) (pairDenominator π δ) n r *
        pathWeight p (by omega) (fun j s _ => treeNormalizer π δ j s) n r) := by
  rw [probability_eq_survival_sum p hp8 n]
  have he : survivalEdge p = fun j r t => normalizedWeightedEdge π δ j r t *
      (pairDenominator π δ j r t * treeNormalizer π δ j r) := by
    funext j r t
    exact normalizedWeightedEdge_factor π δ hδ j r t
  rw [he]
  simp only [pathWeight_mul]

theorem treeNormalizer_valid_bound (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (n : ℕ) (r : Root p (n+1))
    (hv : valid p r.val (n+1)) : treeNormalizer π δ n r ≤ 1 / δ ^ 2 := by
  rw [treeNormalizer_eq_affine π δ hp hp8 n r hv]
  exact (weightedNormalizer_bounds π r.val (n+1) δ hδ _).2

/-- The normalizer at a child is small when its incoming edge is unmarked.
    The first two depths are handled separately in the later product bound. -/
theorem treeNormalizer_unmarked_child (π : ZMod p → Y) (δ ε η : ℝ) (hδ : 0 < δ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (m : ℕ) (r : Root p (m+2)) (t : Fin p)
    (hv : valid p (r.val + t.val * p ^ (m+2)) (m+3))
    (hreg : offsetRegular π r.val (m+2) δ ε)
    (ht : t ∉ exceptionalRows π δ ε η (m+1) r) :
    treeNormalizer π δ (m+2) (childRoot p (m+2) (by omega) r t) ≤
      1 + η + (4 * (2 / δ + 1 / δ ^ 2) / δ) / (p : ℝ) := by
  let s := r.val + t.val * p ^ (m+2)
  have hr := ((mem_admissible_iff p (m+2) r.val).1 r.property).1
  have hm : s % p ^ (m+2) = r.val := child_remainder p r.val t.val (m+2) hr
  have hvold := valid_child_prefix p r.val t.val (m+2) hp.pos hv
  have hc := exceptionalRows_unmarked π δ ε η m r t hvold hreg ht
  change ‖offsetCorrelation π r.val (m+2) δ (offset p s (m+3))‖ ≤ η at hc
  have hc' : ‖offsetCorrelation π s (m+2) δ (offset p s (m+3))‖ ≤ η := by
    calc
      _ = ‖offsetCorrelation π (s % p ^ (m+2)) (m+2) δ (offset p s (m+3))‖ := by
        rw [offsetCorrelation_mod_prefix]
      _ ≤ η := by rw [hm]; exact hc
  rw [treeNormalizer_eq_affine π δ hp hp8 (m+2) (childRoot p (m+2) (by omega) r t) hv]
  exact weightedNormalizer_adjacent π s (m+2) δ η hp hp8 hδ hv _ hc'

end
end Nice11
