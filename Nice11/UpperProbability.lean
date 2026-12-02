import Nice11.UpperPathBounds

/-! Stage 9B: finite probability bound by a union over regular partitions. -/
open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 5000000

/-- A finite cover by two nonnegative contributions per index. -/
theorem finite_two_mass_cover {X I : Type*} [Fintype X]
    (F : Finset I) (f : X → ℝ) (g b : I → X → ℝ) (D T : ℝ)
    (hg : ∀ i x, 0 ≤ g i x) (hb : ∀ i x, 0 ≤ b i x)
    (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hcover : ∀ x, f x ≤ 0 ∨ ∃ i ∈ F, f x ≤ g i x * D + b i x)
    (hgm : ∀ i ∈ F, ∑ x, g i x ≤ 1)
    (hbm : ∀ i ∈ F, ∑ x, b i x ≤ T) :
    (∑ x, f x) ≤ (F.card : ℝ) * (D + T) := by
  have hnon : ∀ i x, 0 ≤ g i x * D + b i x :=
    fun i x => add_nonneg (mul_nonneg (hg i x) hD) (hb i x)
  calc
    _ ≤ ∑ x, ∑ i ∈ F, (g i x * D + b i x) := by
      apply Finset.sum_le_sum
      intro x _
      rcases hcover x with hx | ⟨i, hi, hx⟩
      · exact hx.trans (Finset.sum_nonneg (fun i _ => hnon i x))
      · exact hx.trans (Finset.single_le_sum (fun j _ => hnon j x) hi)
    _ = ∑ i ∈ F, ∑ x, (g i x * D + b i x) := Finset.sum_comm
    _ ≤ ∑ _i ∈ F, (D + T) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hh := mul_le_mul_of_nonneg_right (hgm i hi) hD
      rw [one_mul] at hh
      exact add_le_add hh (hbm i hi)
    _ = _ := by simp [nsmul_eq_mul] <;> ring

variable {p : ℕ} [NeZero p] {Y : Type*}

/-- The exact survival mass at a single root factors under the weighted law. -/
theorem survival_path_weighted_factor (π : ZMod p → Y) (δ : ℝ) (hδ : 0 < δ)
    (hp : 0 < p) (n : ℕ) (r : Root p (n+1)) :
    pathWeight p hp (survivalEdge p) n r =
      pathWeight p hp (normalizedWeightedEdge π δ) n r *
        (pathWeight p hp (pairDenominator π δ) n r *
         pathWeight p hp (fun j s _ => treeNormalizer π δ j s) n r) := by
  have he : survivalEdge p = fun j r t => normalizedWeightedEdge π δ j r t *
      (pairDenominator π δ j r t * treeNormalizer π δ j r) := by
    funext j r t
    exact normalizedWeightedEdge_factor π δ hδ j r t
  rw [he]
  simp only [pathWeight_mul]

/-- Common regular-path likelihood bound when there are at most K cells. -/
def regularPathFactor (p n h K : ℕ) (δ A L : ℝ) : ℝ :=
  Real.exp ((p : ℝ) * depletionPotential δ (1 - 2 * ((n+1 : ℕ) : ℝ) / (p : ℝ)) +
      (K : ℝ) * (2 * (Real.log (1+δ) - Real.log δ))) * (A^2 * L^n * A^h)

theorem regularPathFactor_nonneg (p n h K : ℕ) (δ A L : ℝ)
    (hA : 1 ≤ A) (hL : 1 ≤ L) : 0 ≤ regularPathFactor p n h K δ A L := by
  have hAn : 0 ≤ A := by linarith
  have hLn : 0 ≤ L := by linarith
  unfold regularPathFactor
  positivity

/-- Cell count with a fixed equality implementation, shared by all callers. -/
def upperCellCount {X V : Type*} [Fintype X] (π : X → V) : ℕ :=
  (Finset.univ.image π).card

/-- A regular valid path with at most h marks is controlled pointwise. -/
theorem regular_survival_path_bound (π : ZMod p → Y) (δ ε η A L : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ)
    (hA : 1 ≤ A) (hA' : 1 / δ^2 ≤ A) (hL : 1 ≤ L)
    (hL' : 1 + η + (4 * (2 / δ + 1 / δ^2) / δ) / (p : ℝ) ≤ L)
    (n h K : ℕ) (r : Root p (n+1)) (hv : valid p r.val (n+1))
    (hreg : fullPathRegular π r.val (n+1) δ ε)
    (hcells : upperCellCount π ≤ K)
    (hmarks : badPathCount p hp.pos (exceptionalRows π δ ε η) n r ≤ h) :
    pathWeight p hp.pos (survivalEdge p) n r ≤
      pathWeight p hp.pos (normalizedWeightedEdge π δ) n r * regularPathFactor p n h K δ A L := by
  have hAn : 0 ≤ A := by linarith
  have hLn : 0 ≤ L := by linarith
  have hcorr : 0 ≤ 2 * (Real.log (1+δ) - Real.log δ) := by
    have hh := Real.log_le_log hδ (show δ ≤ 1+δ by linarith)
    linarith
  unfold upperCellCount at hcells
  have hc : ((Finset.univ.image π).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcells
  have hd := pairDenominator_path_bound π δ hδ hp8 n r hv
  have hd' : pathWeight p hp.pos (pairDenominator π δ) n r ≤
      Real.exp ((p : ℝ) * depletionPotential δ (1 - 2 * ((n+1 : ℕ) : ℝ) / (p : ℝ)) +
        (K : ℝ) * (2 * (Real.log (1+δ) - Real.log δ))) := by
    apply hd.trans
    apply Real.exp_le_exp.mpr
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc hcorr)
  have hz := normalizer_path_bound π δ ε η A L hp hp8 hδ hA hA' hL hL' n r hv hreg
  have hz' : pathWeight p hp.pos (fun j s _ => treeNormalizer π δ j s) n r ≤ A^2 * L^n * A^h := by
    apply hz.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hmarks) (by positivity)
  have hzn := pathWeight_nonneg p hp.pos (fun j s _ => treeNormalizer π δ j s)
    (fun j s _ => treeNormalizer_nonneg π δ hδ j s) n r
  have hwn := pathWeight_nonneg p hp.pos (normalizedWeightedEdge π δ)
    (normalizedWeightedEdge_nonneg π δ hδ) n r
  rw [survival_path_weighted_factor π δ hδ hp.pos]
  unfold regularPathFactor
  apply mul_le_mul_of_nonneg_left _ hwn
  exact mul_le_mul hd' hz' hzn (Real.exp_pos _).le

/-- For a single partition, the unrestricted exceptional tail dominates its
    exceptional surviving paths. The covering step does not condition on validity. -/
def exceptionalPathMass (π : ZMod p → Y) (δ ε η : ℝ) (hp : 0 < p)
    (n h : ℕ) (r : Root p (n+1)) : ℝ :=
  if h ≤ badPathCount p hp (exceptionalRows π δ ε η) n r then 1 / (p : ℝ)^n else 0

theorem exceptionalPathMass_nonneg (π : ZMod p → Y) (δ ε η : ℝ) (hp : 0 < p)
    (n h : ℕ) (r : Root p (n+1)) : 0 ≤ exceptionalPathMass π δ ε η hp n h r := by
  unfold exceptionalPathMass
  split <;> positivity

/-- A polynomial-sized cover is not yet required: this works for any finite
    family of quantized-character partitions covering all valid paths. -/
theorem upper_probability_cover {B : Type*} (q : ZMod p → ZMod p → B)
    (F : Finset (Finset (ZMod p))) (δ ε η ν A L : ℝ)
    (hp : Nat.Prime p) (hp8 : 8 < p) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hbound : 4 * (ε^2 / (δ^2 * η^2)) ≤ ν)
    (hA : 1 ≤ A) (hA' : 1 / δ^2 ≤ A) (hL : 1 ≤ L)
    (hL' : 1 + η + (4 * (2 / δ + 1 / δ^2) / δ) / (p : ℝ) ≤ L)
    (n h K : ℕ)
    (hcover : ∀ r : Root p (n+1), valid p r.val (n+1) →
      ∃ S ∈ F, upperCellCount (selectedPartition q S) ≤ K ∧
        fullPathRegular (selectedPartition q S) r.val (n+1) δ ε) :
    probability p (n+1) ≤ (F.card : ℝ) *
      (regularPathFactor p n h K δ A L + (2 : ℝ)^n * ν^h) := by
  rw [probability_eq_survival_sum p hp8 n]
  let g : Finset (ZMod p) → Root p (n+1) → ℝ := fun S r =>
    pathWeight p hp.pos (normalizedWeightedEdge (selectedPartition q S) δ) n r
  let b : Finset (ZMod p) → Root p (n+1) → ℝ := fun S r =>
    exceptionalPathMass (selectedPartition q S) δ ε η hp.pos n h r
  have hg : ∀ S r, 0 ≤ g S r := fun S r => pathWeight_nonneg p hp.pos
    (normalizedWeightedEdge (selectedPartition q S) δ)
    (normalizedWeightedEdge_nonneg (selectedPartition q S) δ hδ) n r
  have hb : ∀ S r, 0 ≤ b S r := fun S r =>
    exceptionalPathMass_nonneg (selectedPartition q S) δ ε η hp.pos n h r
  have hD := regularPathFactor_nonneg p n h K δ A L hA hL
  apply finite_two_mass_cover F _ g b _ _ hg hb hD (by positivity)
  · intro r
    by_cases hv : valid p r.val (n+1)
    · right
      obtain ⟨S, hS, hc, hr⟩ := hcover r hv
      refine ⟨S, hS, ?_⟩
      by_cases hm : h ≤ badPathCount p hp.pos (exceptionalRows (selectedPartition q S) δ ε η) n r
      · rw [survival_path_exact p hp8 n r, if_pos hv]
        have he : b S r = 1 / (p : ℝ)^n := by simp only [b, exceptionalPathMass, if_pos hm]
        rw [he]
        exact le_add_of_nonneg_left (mul_nonneg (hg S r) hD)
      · have hh := regular_survival_path_bound (selectedPartition q S) δ ε η A L hp hp8 hδ
          hA hA' hL hL' n h K r hv hr hc (by omega)
        exact hh.trans (le_add_of_nonneg_right (hb S r))
    · left
      rw [survival_path_exact p hp8 n r, if_neg hv]
  · intro S _
    exact normalizedWeighted_path_mass (selectedPartition q S) δ hδ hp8 n
  · intro S _
    exact exceptionalRows_tail (selectedPartition q S) δ ε η ν hp hp8 hδ hε hη hν hν1 hbound n h

/-- Finite upper bound with constants K and d independent of p, obtained from
    the verified uniform path regularity family. -/
theorem uniform_upper_probability (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ d K N : ℕ, ∀ (p : ℕ) (hp : Nat.Prime p), 8 < p → N ≤ p →
      ∀ (η ν A L : ℝ) (n h : ℕ), n+1 ≤ p →
      0 < η → 0 < ν → ν ≤ 1 → 4 * (ε^2 / (δ^2 * η^2)) ≤ ν →
      1 ≤ A → 1 / δ^2 ≤ A → 1 ≤ L →
      1 + η + (4 * (2 / δ + 1 / δ^2) / δ) / (p : ℝ) ≤ L →
      probability p (n+1) ≤ ((p : ℝ)+1)^d *
        (regularPathFactor p n h K δ A L + (2 : ℝ)^n * ν^h) := by
  obtain ⟨C, d, N, hfamily⟩ := uniform_path_regular_family δ ε hδ hε
  refine ⟨d, (C.card+1)^d, N, ?_⟩
  intro p hp hp8 hN η ν A L n h hn hη hν hν1 hbound hA hA' hL hL'
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨q, hcard, hpath⟩ := hfamily p hN
  have hcover : ∀ r : Root p (n+1), valid p r.val (n+1) →
      ∃ S ∈ frequencyFamily p d,
        upperCellCount (selectedPartition q S) ≤ (C.card+1)^d ∧
        fullPathRegular (selectedPartition q S) r.val (n+1) δ ε := by
    intro r hv
    obtain ⟨S, hS, hc, hr⟩ := hpath r.val (n+1) hn hv
    refine ⟨S, hS, ?_, ?_⟩
    · -- Count cells directly to avoid reliance on a particular decidable equality instance.
      unfold upperCellCount
      calc
        _ ≤ Fintype.card (↥S → ↥C) := Finset.card_le_univ _
        _ = Fintype.card ↥C ^ S.card := by simp only [Fintype.card_fun, Fintype.card_coe]
        _ ≤ (C.card + 1)^d := by
          rw [Fintype.card_coe]
          exact (Nat.pow_le_pow_left (Nat.le_succ C.card) S.card).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) ((frequencyFamily_mem d S).1 hS))
    · intro j hj a ha
      have hh := hr j hj a
      unfold offsetResidual
      rw [availableDigit_mod_prefix p r.val j hp.pos] at hh
      exact hh
  have hh := upper_probability_cover q (frequencyFamily p d) δ ε η ν A L hp hp8 hδ hε.le hη
    hν hν1 hbound hA hA' hL hL' n h ((C.card+1)^d) hcover
  have hc : ((frequencyFamily p d).card : ℝ) ≤ ((p : ℝ)+1)^d := by exact_mod_cast hcard
  have hD := regularPathFactor_nonneg p n h ((C.card+1)^d) δ A L hA hL
  exact hh.trans (mul_le_mul_of_nonneg_right hc (add_nonneg hD (by positivity)))

end
end Nice11
