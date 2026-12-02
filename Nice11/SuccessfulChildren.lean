import Nice11.RootTree
import Nice11.Counting

/-! Stage 3B: successful children and exact finite counting. -/

open scoped BigOperators

namespace Nice11

noncomputable section

/-- The two new output positions. -/
def nextIndex (j : ℕ) (b : Fin 2) : Fin 2 × Fin (j + 1) := (b, ⟨j, by omega⟩)

theorem index_old_or_new (j : ℕ) (i : Fin 2 × Fin (j + 1)) :
    (∃ a : Fin 2 × Fin j, oldIndex j a = i) ∨ i = nextIndex j i.1 := by
  by_cases h : i.2.val < j
  · left
    refine ⟨(i.1, ⟨i.2.val, h⟩), ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      rfl
  · right
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hi := i.2.isLt
      change i.2.val = j
      omega

theorem old_ne_next (j : ℕ) (a : Fin 2 × Fin j) (b : Fin 2) :
    oldIndex j a ≠ nextIndex j b := by
  intro h
  have hh := congrArg (fun x : Fin 2 × Fin (j + 1) => x.2.val) h
  change a.2.val = j at hh
  have ha := a.2.isLt
  omega

theorem fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

def nextSquare (p r t j : ℕ) : ZMod p :=
  (digit p ((r + t * p ^ j) ^ 2) j : ZMod p)

def nextCube (p r t j : ℕ) : ZMod p :=
  (digit p ((r + t * p ^ j) ^ 3) j : ZMod p)

theorem next_square_label (p r t j : ℕ) :
    (outputDigit p (r + t * p ^ j) (j + 1) (nextIndex j 0) : ZMod p) =
      nextSquare p r t j := by
  simp [outputDigit, nextIndex, nextSquare]

theorem next_cube_label (p r t j : ℕ) :
    (outputDigit p (r + t * p ^ j) (j + 1) (nextIndex j 1) : ZMod p) =
      nextCube p r t j := by
  simp [outputDigit, nextIndex, nextCube]

theorem valid_iff_label_injective (p r j : ℕ) (hp : 0 < p) :
    valid p r j ↔ Function.Injective (fun i : Fin 2 × Fin j =>
      (outputDigit p r j i : ZMod p)) := by
  constructor
  · exact outputLabel_injective p r j hp
  · intro h a b hab
    apply h
    exact congrArg (fun x : ℕ => (x : ZMod p)) hab

/-- Validity of a child is exactly validity of the parent and three new inequalities. -/
theorem valid_child_iff (p r t j : ℕ) (hp : 0 < p) :
    valid p (r + t * p ^ j) (j + 1) ↔
      valid p r j ∧ nextSquare p r t j ∉ usedLabels p r j ∧
        nextCube p r t j ∉ usedLabels p r j ∧
          nextSquare p r t j ≠ nextCube p r t j := by
  classical
  let L : Fin 2 × Fin (j + 1) → ZMod p :=
    fun i => (outputDigit p (r + t * p ^ j) (j + 1) i : ZMod p)
  have ho (a : Fin 2 × Fin j) : L (oldIndex j a) = (outputDigit p r j a : ZMod p) := by
    unfold L
    rw [old_output_unchanged p r t j hp a]
  have hs : L (nextIndex j 0) = nextSquare p r t j := next_square_label p r t j
  have hc : L (nextIndex j 1) = nextCube p r t j := next_cube_label p r t j
  constructor
  · intro hv
    have hi : Function.Injective L := outputLabel_injective p _ _ hp hv
    refine ⟨valid_child_prefix p r t j hp hv, ?_, ?_, ?_⟩
    · intro hm
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
      apply old_ne_next j a 0
      apply hi
      exact (ho a).trans (ha.trans hs.symm)
    · intro hm
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
      apply old_ne_next j a 1
      apply hi
      exact (ho a).trans (ha.trans hc.symm)
    · intro h
      have hh := hi (hs.trans (h.trans hc.symm))
      have hh' := congrArg (fun x : Fin 2 × Fin (j + 1) => x.1) hh
      change (0 : Fin 2) = 1 at hh'
      exact (by decide : (0 : Fin 2) ≠ 1) hh'
  · rintro ⟨hv, hS, hC, hSC⟩
    apply (valid_iff_label_injective p _ _ hp).2
    change Function.Injective L
    have hi := outputLabel_injective p r j hp hv
    have hnot (a : Fin 2 × Fin j) (b : Fin 2) : L (oldIndex j a) ≠ L (nextIndex j b) := by
      intro h
      rcases fin_two_cases b with rfl | rfl
      · apply hS
        apply Finset.mem_image.mpr
        exact ⟨a, Finset.mem_univ a, (ho a).symm.trans (h.trans hs)⟩
      · apply hC
        apply Finset.mem_image.mpr
        exact ⟨a, Finset.mem_univ a, (ho a).symm.trans (h.trans hc)⟩
    intro a b h
    rcases index_old_or_new j a with ⟨a', ha⟩ | ha
    · subst a
      rcases index_old_or_new j b with ⟨b', hb⟩ | hb
      · subst b
        exact congrArg (oldIndex j) (hi ((ho a').symm.trans (h.trans (ho b'))))
      · exact False.elim (hnot a' b.1 (h.trans (congrArg L hb)))
    · rcases index_old_or_new j b with ⟨b', hb⟩ | hb
      · subst b
        exact False.elim (hnot b' a.1 (h.symm.trans (congrArg L ha)))
      · have he : L (nextIndex j a.1) = L (nextIndex j b.1) :=
          (congrArg L ha).symm.trans (h.trans (congrArg L hb))
        have hab : a.1 = b.1 := by
          rcases fin_two_cases a.1 with h0 | h1 <;>
            rcases fin_two_cases b.1 with h0' | h1'
          · exact h0.trans h0'.symm
          · rw [h0, h1', hs, hc] at he
            exact False.elim (hSC he)
          · rw [h1, h0', hc, hs] at he
            exact False.elim (hSC he.symm)
          · exact h1.trans h1'.symm
        exact ha.trans ((congrArg (nextIndex j) hab).trans hb.symm)

/-- The set of root digits that preserve validity. -/
def successfulDigits (p r j : ℕ) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun t : Fin p => valid p (r + t.val * p ^ j) (j + 1))

/-- The equivalent set of square output labels. -/
def successfulLabels (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (c : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun y => y ∉ S ∧ 3 * y + c ∉ S ∧ y ≠ 3 * y + c)

theorem mem_successfulDigits (p r j : ℕ) (t : Fin p) :
    t ∈ successfulDigits p r j ↔ valid p (r + t.val * p ^ j) (j + 1) := by
  classical
  simp [successfulDigits]

theorem mem_successfulLabels (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (c y : ZMod p) :
    y ∈ successfulLabels p S c ↔ y ∉ S ∧ 3 * y + c ∉ S ∧ y ≠ 3 * y + c := by
  simp [successfulLabels]

theorem successful_digit_label_iff (p r j : ℕ) [NeZero p] (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) (t : Fin p) :
    t ∈ successfulDigits p r j ↔
      squareNextEquiv p r j hp hp8 hj hr t ∈ successfulLabels p (usedLabels p r j) (offset p r j) := by
  rw [mem_successfulDigits, valid_child_iff p r t.val j hp.pos, mem_successfulLabels]
  have h : nextCube p r t.val j = 3 * nextSquare p r t.val j + offset p r j :=
    affine_digit_pair p r t.val j hp.pos hj hr
  rw [h]
  -- The equivalence's forward map is definitionally the actual square digit.
  change (valid p r j ∧ nextSquare p r t.val j ∉ usedLabels p r j ∧
      3 * nextSquare p r t.val j + offset p r j ∉ usedLabels p r j ∧
      nextSquare p r t.val j ≠ 3 * nextSquare p r t.val j + offset p r j) ↔
      (nextSquare p r t.val j ∉ usedLabels p r j ∧
      3 * nextSquare p r t.val j + offset p r j ∉ usedLabels p r j ∧
      nextSquare p r t.val j ≠ 3 * nextSquare p r t.val j + offset p r j)
  exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩

theorem successful_card_eq (p r j : ℕ) [NeZero p] (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) :
    (successfulDigits p r j).card = (successfulLabels p (usedLabels p r j) (offset p r j)).card := by
  classical
  let e := squareNextEquiv p r j hp hp8 hj hr
  have hmem (t : Fin p) : t ∈ successfulDigits p r j ↔
      e t ∈ successfulLabels p (usedLabels p r j) (offset p r j) :=
    successful_digit_label_iff p r j hp hp8 hj hr hv t
  have h : (successfulDigits p r j).image e = successfulLabels p (usedLabels p r j) (offset p r j) := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hy
      rw [← he]
      exact (hmem t).1 ht
    · intro hy
      refine Finset.mem_image.mpr ⟨e.symm y, (hmem _).2 ?_, e.apply_symm_apply y⟩
      simpa only [e.apply_symm_apply] using hy
  rw [← h, Finset.card_image_of_injective _ e.injective]

/-- A finite counting bound for affine avoidance. -/
theorem successfulLabels_lower (p : ℕ) [NeZero p] (hp : Nat.Prime p) (hp8 : 8 < p)
    (S : Finset (ZMod p)) (c : ZMod p) :
    p ≤ (successfulLabels p S c).card + 2 * S.card + 1 := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(3 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by simpa using h
    have hm := nat_mod_eq_of_zmod_eq p 3 0 h'
    rw [Nat.mod_eq_of_lt (show 3 < p by omega), Nat.zero_mod] at hm
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(2 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by simpa using h
    have hm := nat_mod_eq_of_zmod_eq p 2 0 h'
    rw [Nat.mod_eq_of_lt (show 2 < p by omega), Nat.zero_mod] at hm
    omega
  let B : Finset (ZMod p) := Finset.univ.filter (fun y => 3 * y + c ∈ S)
  let F : Finset (ZMod p) := Finset.univ.filter (fun y => y = 3 * y + c)
  have hi : Function.Injective (fun y : ZMod p => 3 * y + c) := by
    intro a b h
    have h' := add_right_cancel h
    have hm : (3 : ZMod p) * (a - b) = 0 := by rw [mul_sub, h', sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h3)
  have hB : B.card ≤ S.card := by
    have hsub : B.image (fun y => 3 * y + c) ⊆ S := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp ha).2
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hi] at h
  have hF : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' : a = 3 * a + c := (Finset.mem_filter.mp ha).2
    have hb' : b = 3 * b + c := (Finset.mem_filter.mp hb).2
    have hm : (2 : ZMod p) * (a - b) = 0 := by linear_combination -ha' + hb'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h2)
  have hcover : (Finset.univ : Finset (ZMod p)) ⊆ ((successfulLabels p S c ∪ S) ∪ B) ∪ F := by
    intro y _
    by_cases hS : y ∈ S
    · simp [hS]
    by_cases hB' : 3 * y + c ∈ S
    · have hy : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hB'⟩
      simp [hy]
    by_cases hF' : y = 3 * y + c
    · have hy : y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hF'⟩
      simp [hy]
    have hy := (mem_successfulLabels p S c y).2 ⟨hS, hB', hF'⟩
    simp [hy]
  have h := Finset.card_le_card hcover
  have h0 : (Finset.univ : Finset (ZMod p)).card = p := by simp
  rw [h0] at h
  have h1 := Finset.card_union_le (successfulLabels p S c) S
  have h2' := Finset.card_union_le (successfulLabels p S c ∪ S) B
  have h3' := Finset.card_union_le ((successfulLabels p S c ∪ S) ∪ B) F
  omega

/-- Uniform deterministic survival bound, before any Fourier estimates. -/
theorem successfulDigits_lower (p r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) :
    p ≤ (successfulDigits p r j).card + 4 * j + 1 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [successful_card_eq p r j hp hp8 hj hr hv]
  have h := successfulLabels_lower p hp hp8 (usedLabels p r j) (offset p r j)
  rw [usedLabels_card p r j hp.pos hv] at h
  omega

theorem successfulDigits_pos (p r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) (hv : valid p r j) (hdepth : 4 * j + 1 < p) :
    0 < (successfulDigits p r j).card := by
  have h := successfulDigits_lower p r j hp hp8 hj hr hv
  omega

/-- The greedy offset probability bound, conditioned on choosing a valid child. -/
theorem greedy_offset_bound (p r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n + 2)) (c : ZMod p) :
    (((successfulDigits p r (n + 2)).filter (fun t =>
      offset p (r + t.val * p ^ (n + 2)) (n + 3) = c)).card : ℝ) /
        ((successfulDigits p r (n + 2)).card : ℝ) ≤
      4 / ((successfulDigits p r (n + 2)).card : ℝ) := by
  have h : (((successfulDigits p r (n + 2)).filter (fun t =>
      offset p (r + t.val * p ^ (n + 2)) (n + 3) = c)).card : ℝ) ≤ 4 := by
    exact_mod_cast restricted_offset_bound p r n hp hp8 hr hv c (successfulDigits p r (n + 2))
  exact div_le_div_of_nonneg_right h (by positivity)

end
end Nice11
