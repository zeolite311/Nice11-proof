import Nice11.DepletionPotential

/-! Stage 6B: connect the depletion bound to the actual available-digit path. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 3000000

variable {X Y : Type*} [Fintype X]

/-- A fiber indexed by its label, rather than by a representative point. -/
def depletionFiber (π : X → Y) (b : Y) : Finset X :=
  Finset.univ.filter (fun x => π x = b)

def depletionMass (π : X → Y) (b : Y) : ℝ :=
  (depletionFiber π b).card

def depletionRemaining (π : X → Y) (u : X → ℝ) (b : Y) : ℝ :=
  ∑ x ∈ depletionFiber π b, u x

theorem depletion_fiber_sum (π : X → Y) (u : X → ℝ) :
    (∑ b ∈ Finset.univ.image π, depletionRemaining π u b) = ∑ x, u x := by
  unfold depletionRemaining depletionFiber
  exact Finset.sum_fiberwise_of_maps_to
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) u

theorem depletion_mass_sum (π : X → Y) :
    (∑ b ∈ Finset.univ.image π, depletionMass π b) = (Fintype.card X : ℝ) := by
  simpa [depletionRemaining, depletionMass, nsmul_eq_mul] using
    (depletion_fiber_sum π (fun _ => (1 : ℝ)))

theorem depletion_mass_pos (π : X → Y) (b : Y) (hb : b ∈ Finset.univ.image π) :
    0 < depletionMass π b := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  have h : 0 < (depletionFiber π (π x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  unfold depletionMass
  exact_mod_cast h

theorem depletion_average_eq (π : X → Y) (u : X → ℝ) (x : X) :
    cellAverage π u x = depletionRemaining π u (π x) / depletionMass π (π x) := by
  rfl

/-- Charging all removed points at their old cell averages equals the cell charge. -/
theorem depletion_charge_eq (π : X → Y) (u v : X → ℝ) (δ : ℝ) :
    (∑ x, (u x - v x) * Real.log (cellAverage π u x + δ)) =
      ∑ b ∈ Finset.univ.image π,
        (depletionRemaining π u b - depletionRemaining π v b) *
          Real.log (depletionRemaining π u b / depletionMass π b + δ) := by
  calc
    _ = ∑ b ∈ Finset.univ.image π, ∑ x ∈ depletionFiber π b,
        (u x - v x) * Real.log (cellAverage π u x + δ) :=
      (depletion_fiber_sum π (fun x => (u x - v x) * Real.log (cellAverage π u x + δ))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [depletionRemaining, ← Finset.sum_sub_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have he : π x = b := by
        change x ∈ Finset.univ.filter (fun y => π y = b) at hx
        exact (Finset.mem_filter.mp hx).2
      rw [depletion_average_eq π u x, he]
      rfl

/-- Generic pointwise version of Stage 6A for decreasing functions. -/
theorem depletion_point_path (π : X → Y) (u : ℕ → X → ℝ) (δ Q : ℝ) (k : ℕ)
    (hδ : 0 < δ) (hQ : 0 ≤ Q) (hstart : ∀ x, u 0 x = 1)
    (hpos : ∀ j ≤ k, ∀ x, 0 ≤ u j x)
    (hmono : ∀ j < k, ∀ x, u (j + 1) x ≤ u j x)
    (hloss : ∀ j < k, (∑ x, (u j x - u (j + 1) x)) ≤ 2)
    (hmean : (∑ x, u k x) = (Fintype.card X : ℝ) * Q) :
    (∑ j ∈ Finset.range k, ∑ x, (u j x - u (j + 1) x) *
      Real.log (cellAverage π (u j) x + δ)) ≤
      (Fintype.card X : ℝ) * depletionPotential δ Q +
        ((Finset.univ.image π).card : ℝ) * (2 * (Real.log (1 + δ) - Real.log δ)) := by
  let A := Finset.univ.image π
  let m := depletionMass π
  let n := fun j => depletionRemaining π (u j)
  have hs : ∀ b ∈ A, n 0 b = m b := by
    intro b hb
    simp [n, m, depletionRemaining, depletionMass, hstart]
  have hn : ∀ b ∈ A, ∀ j ≤ k, 0 ≤ n j b := by
    intro b hb j hj
    exact Finset.sum_nonneg (fun x _ => hpos j hj x)
  have hstep : ∀ b ∈ A, ∀ j < k, n (j+1) b ≤ n j b ∧ n j b - n (j+1) b ≤ 2 := by
    intro b hb j hj
    constructor
    · exact Finset.sum_le_sum (fun x _ => hmono j hj x)
    · change (∑ x ∈ depletionFiber π b, u j x) -
        (∑ x ∈ depletionFiber π b, u (j+1) x) ≤ 2
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ x, (u j x - u (j+1) x) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro x hx hx'
          exact sub_nonneg.mpr (hmono j hj x)
        _ ≤ 2 := hloss j hj
  have hm : ∀ b ∈ A, 0 < m b := fun b hb => depletion_mass_pos π b hb
  have hfinal : (∑ b ∈ A, n k b) = (∑ b ∈ A, m b) * Q := by
    change (∑ b ∈ Finset.univ.image π, depletionRemaining π (u k) b) =
      (∑ b ∈ Finset.univ.image π, depletionMass π b) * Q
    rw [depletion_fiber_sum, depletion_mass_sum, hmean]
  have h := depletion_partition_path A m n δ Q k hδ hQ hm hs hn hstep hfinal
  change (∑ j ∈ Finset.range k, ∑ b ∈ A, (n j b - n (j+1) b) *
      Real.log (n j b / m b + δ)) ≤ _ at h
  have he : (∑ b ∈ A, m b) = (Fintype.card X : ℝ) := depletion_mass_sum π
  rw [he] at h
  calc
    _ = ∑ j ∈ Finset.range k, ∑ b ∈ A, (n j b - n (j+1) b) *
      Real.log (n j b / m b + δ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact depletion_charge_eq π (u j) (u (j+1)) δ
    _ ≤ _ := h

/-- Availability is decreasing as more output positions are exposed. -/
theorem availableDigit_mono (p r j l : ℕ) (hjl : j ≤ l) (x : ZMod p) :
    availableDigit p r l x ≤ availableDigit p r j x := by
  by_cases hx : x ∈ usedLabels p r j
  · have hy := usedLabels_mono_depth p r j l hjl hx
    simp [availableDigit, hx, hy]
  · by_cases hy : x ∈ usedLabels p r l <;> simp [availableDigit, hx, hy]

theorem availableDigit_zero_depth (p r : ℕ) (x : ZMod p) : availableDigit p r 0 x = 1 := by
  have h : x ∉ usedLabels p r 0 := by
    intro hx
    obtain ⟨i, _, _⟩ := Finset.mem_image.mp hx
    exact Fin.elim0 i.2
  simp [availableDigit, h]

theorem availableDigit_sum {p : ℕ} [NeZero p] (r k : ℕ) (hv : valid p r k) :
    (∑ x : ZMod p, availableDigit p r k x) = (p : ℝ) - 2 * (k : ℝ) := by
  have h := availableDigit_l1 (p := p) r 0 k (Nat.zero_le k) hv
  have he : (∑ x : ZMod p, |availableDigit p r 0 x - availableDigit p r k x|) =
      (p : ℝ) - ∑ x : ZMod p, availableDigit p r k x := by
    calc
      _ = ∑ x : ZMod p, ((1 : ℝ) - availableDigit p r k x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [availableDigit_zero_depth, abs_of_nonneg (sub_nonneg.mpr (availableDigit_bounds p r k x).2)]
      _ = _ := by simp [Finset.sum_sub_distrib, ZMod.card]
  rw [he] at h
  push_cast at h
  linarith

/-- Full depletion bound on the original fixed-root path, charging every newly
    occupied label at the pre-step average of its cell. -/
theorem valid_path_depletion {p : ℕ} [NeZero p] (π : ZMod p → Y) (r k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hv : valid p r k) :
    (∑ j ∈ Finset.range k, ∑ x : ZMod p,
      (availableDigit p r j x - availableDigit p r (j+1) x) *
        Real.log (cellAverage π (availableDigit p r j) x + δ)) ≤
      (p : ℝ) * depletionPotential δ (1 - 2 * (k : ℝ) / (p : ℝ)) +
        ((Finset.univ.image π).card : ℝ) * (2 * (Real.log (1 + δ) - Real.log δ)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hsum := availableDigit_sum r k hv
  have hn : 0 ≤ (∑ x : ZMod p, availableDigit p r k x) :=
    Finset.sum_nonneg (fun x _ => (availableDigit_bounds p r k x).1)
  have hQ : 0 ≤ 1 - 2 * (k : ℝ) / (p : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hp]
    linarith
  have hm : (∑ x : ZMod p, availableDigit p r k x) =
      (Fintype.card (ZMod p) : ℝ) * (1 - 2 * (k : ℝ) / (p : ℝ)) := by
    rw [ZMod.card, hsum]
    field_simp [ne_of_gt hp] <;> ring
  have hloss : ∀ j < k, (∑ x : ZMod p,
      (availableDigit p r j x - availableDigit p r (j+1) x)) ≤ 2 := by
    intro j hj
    have hh := availableDigit_l1 (p := p) r j (j+1) (by omega)
      (valid_mono_depth p r (j+1) k (by omega) hv)
    have he : (∑ x : ZMod p, |availableDigit p r j x - availableDigit p r (j+1) x|) =
        ∑ x : ZMod p, (availableDigit p r j x - availableDigit p r (j+1) x) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact abs_of_nonneg (sub_nonneg.mpr (availableDigit_mono p r j (j+1) (by omega) x))
    rw [he] at hh
    push_cast at hh
    linarith
  have h := depletion_point_path π (availableDigit p r) δ
    (1 - 2 * (k : ℝ) / (p : ℝ)) k hδ hQ (availableDigit_zero_depth p r)
    (fun j _ x => (availableDigit_bounds p r j x).1)
    (fun j _ x => availableDigit_mono p r j (j+1) (by omega) x) hloss hm
  simpa only [ZMod.card] using h

/-- The two labels exposed at depth j in a fixed integer. -/
theorem usedLabels_succ_pair (p r j : ℕ) :
    usedLabels p r (j+1) =
      insert (nextSquare p r 0 j) (insert (nextCube p r 0 j) (usedLabels p r j)) := by
  have hs : (outputDigit p r (j+1) (nextIndex j 0) : ZMod p) = nextSquare p r 0 j := by
    simpa using next_square_label p r 0 j
  have hc : (outputDigit p r (j+1) (nextIndex j 1) : ZMod p) = nextCube p r 0 j := by
    simpa using next_cube_label p r 0 j
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    rcases index_old_or_new j i with ⟨a, rfl⟩ | he
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hi⟩
    · rcases fin_two_cases i.1 with hb | hb
      · have hi' : i = nextIndex j 0 := he.trans (congrArg (nextIndex j) hb)
        rw [hi', hs] at hi
        rw [← hi]
        exact Finset.mem_insert_self _ _
      · have hi' : i = nextIndex j 1 := he.trans (congrArg (nextIndex j) hb)
        rw [hi', hc] at hi
        rw [← hi]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro hx
    rcases Finset.mem_insert.mp hx with he | he
    · exact Finset.mem_image.mpr ⟨nextIndex j 0, Finset.mem_univ _, hs.trans he.symm⟩
    · rcases Finset.mem_insert.mp he with he' | he'
      · exact Finset.mem_image.mpr ⟨nextIndex j 1, Finset.mem_univ _, hc.trans he'.symm⟩
      · exact usedLabels_mono_depth p r j (j+1) (by omega) he'

/-- For a valid step, the weighted availability loss is exactly the two
    newly used labels, even when both belong to the same partition cell. -/
theorem availableDigit_pair_charge {p : ℕ} [NeZero p] (r j : ℕ)
    (hv : valid p r (j+1)) (w : ZMod p → ℝ) :
    (∑ x : ZMod p, (availableDigit p r j x - availableDigit p r (j+1) x) * w x) =
      w (nextSquare p r 0 j) + w (nextCube p r 0 j) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hv' : valid p (r + 0 * p ^ j) (j+1) := by simpa using hv
  obtain ⟨_, hy, hz, hyz⟩ := (valid_child_iff p r 0 j hp).mp hv'
  let y := nextSquare p r 0 j
  let z := nextCube p r 0 j
  change y ∉ usedLabels p r j at hy
  change z ∉ usedLabels p r j at hz
  change y ≠ z at hyz
  have hset : usedLabels p r (j+1) = insert y (insert z (usedLabels p r j)) :=
    usedLabels_succ_pair p r j
  have hpt (x : ZMod p) :
      (availableDigit p r j x - availableDigit p r (j+1) x) * w x =
        (if x = y then w x else 0) + (if x = z then w x else 0) := by
    by_cases hxy : x = y
    · subst x
      simp [availableDigit, hset, hy, hyz]
    · by_cases hxz : x = z
      · subst x
        simp [availableDigit, hset, hz, Ne.symm hyz]
      · by_cases hx : x ∈ usedLabels p r j <;>
          simp [availableDigit, hset, hxy, hxz, hx]
  calc
    _ = ∑ x : ZMod p, ((if x = y then w x else 0) + (if x = z then w x else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hpt x
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [y, z]

/-- Logarithmic charge of the two new digits at their old cell densities. -/
def pathPairLog {p : ℕ} [NeZero p] (π : ZMod p → Y) (r : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  Real.log (cellAverage π (availableDigit p r j) (nextSquare p r 0 j) + δ) +
    Real.log (cellAverage π (availableDigit p r j) (nextCube p r 0 j) + δ)

theorem valid_path_pair_depletion {p : ℕ} [NeZero p] (π : ZMod p → Y) (r k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hv : valid p r k) :
    (∑ j ∈ Finset.range k, pathPairLog π r δ j) ≤
      (p : ℝ) * depletionPotential δ (1 - 2 * (k : ℝ) / (p : ℝ)) +
        ((Finset.univ.image π).card : ℝ) * (2 * (Real.log (1 + δ) - Real.log δ)) := by
  have he : (∑ j ∈ Finset.range k, ∑ x : ZMod p,
      (availableDigit p r j x - availableDigit p r (j+1) x) *
        Real.log (cellAverage π (availableDigit p r j) x + δ)) =
      ∑ j ∈ Finset.range k, pathPairLog π r δ j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact availableDigit_pair_charge r j (valid_mono_depth p r (j+1) k (by omega) hv)
      (fun x => Real.log (cellAverage π (availableDigit p r j) x + δ))
  rw [← he]
  exact valid_path_depletion π r k δ hδ hv

/-- The depth-zero charge is nonnegative, so it can be omitted from the bound. -/
theorem pathPairLog_zero_nonneg {p : ℕ} [NeZero p] (π : ZMod p → Y) (r : ℕ)
    (δ : ℝ) (hδ : 0 < δ) : 0 ≤ pathPairLog π r δ 0 := by
  have hav (x : ZMod p) : cellAverage π (availableDigit p r 0) x = 1 := by
    have hm : ((partitionCell π x).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (partitionCell_pos π x))
    simp [cellAverage, availableDigit_zero_depth, hm]
  simp only [pathPairLog, hav]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  linarith

theorem valid_path_pair_depletion_after_first {p : ℕ} [NeZero p] (π : ZMod p → Y)
    (r n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hv : valid p r (n+1)) :
    (∑ j ∈ Finset.range n, pathPairLog π r δ (j+1)) ≤
      (p : ℝ) * depletionPotential δ (1 - 2 * ((n+1 : ℕ) : ℝ) / (p : ℝ)) +
        ((Finset.univ.image π).card : ℝ) * (2 * (Real.log (1 + δ) - Real.log δ)) := by
  have h := valid_path_pair_depletion π r (n+1) δ hδ hv
  rw [Finset.sum_range_succ'] at h
  linarith only [h, pathPairLog_zero_nonneg π r δ hδ]

end
end Nice11
