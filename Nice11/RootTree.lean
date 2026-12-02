import Nice11.DigitArithmetic

/-! Stage 3A: the exact finite root tree and its one-step laws. -/

namespace Nice11

abbrev Root (p j : ℕ) := ↥(admissibleRoots p j)

/-- Membership in the frozen sample space. -/
theorem mem_admissible_iff (p j r : ℕ) :
    r ∈ admissibleRoots p j ↔ r < p ^ j ∧ r % p = 2 := by
  simp [admissibleRoots]

/-- A root extension preserves the units digit at every positive depth. -/
theorem child_units (p r t j : ℕ) (hj : 0 < j) :
    (r + t * p ^ j) % p = r % p := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ, Nat.add_mod]
  have h : (t * (p ^ n * p)) % p = 0 := by
    rw [← mul_assoc]
    simp
  rw [h, add_zero, Nat.mod_mod]

/-- Splitting off the highest digit gives the parent and new digit. -/
theorem child_remainder (p r t j : ℕ) (hr : r < p ^ j) :
    (r + t * p ^ j) % p ^ j = r := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
  have h : (t * p ^ j) % p ^ j = 0 := by simp
  rw [h, add_zero, Nat.mod_eq_of_lt hr]

theorem child_quotient (p r t j : ℕ) (hp : 0 < p) (hr : r < p ^ j) :
    (r + t * p ^ j) / p ^ j = t := by
  rw [nat_div_shift r t (p ^ j) (pow_pos hp j), Nat.div_eq_of_lt hr, zero_add]

theorem child_lt (p r t j : ℕ) (hr : r < p ^ j) (ht : t < p) :
    r + t * p ^ j < p ^ (j + 1) := by
  calc
    r + t * p ^ j < p ^ j + t * p ^ j := Nat.add_lt_add_right hr _
    _ = (t + 1) * p ^ j := by ring
    _ ≤ p * p ^ j := Nat.mul_le_mul_right _ (by omega)
    _ = p ^ (j + 1) := by rw [pow_succ]; ring

/-- Each admissible parent has exactly the p unrestricted children. -/
def childRoot (p j : ℕ) (hj : 0 < j) (r : Root p j) (t : Fin p) :
    Root p (j + 1) := by
  refine ⟨r.val + t.val * p ^ j, (mem_admissible_iff _ _ _).2 ?_⟩
  have hr := (mem_admissible_iff p j r.val).1 r.property
  exact ⟨child_lt p r.val t.val j hr.1 t.isLt,
    (child_units p r.val t.val j hj).trans hr.2⟩

/-- The parent is itself an admissible root. -/
def parentRoot (p j : ℕ) (hp : 0 < p) (hj : 0 < j)
    (r : Root p (j + 1)) : Root p j := by
  refine ⟨r.val % p ^ j, (mem_admissible_iff _ _ _).2 ?_⟩
  refine ⟨Nat.mod_lt _ (pow_pos hp j), ?_⟩
  have hr := (mem_admissible_iff p (j + 1) r.val).1 r.property
  have he := Nat.mod_add_div r.val (p ^ j)
  have hd := child_units p (r.val % p ^ j) (r.val / p ^ j) j hj
  have h : r.val % p ^ j + (r.val / p ^ j) * p ^ j = r.val := by
    simpa only [mul_comm (r.val / p ^ j) (p ^ j)] using he
  rw [h, hr.2] at hd
  exact hd.symm

/-- The quotient is a legal next root digit. -/
def lastRootDigit (p j : ℕ) (hp : 0 < p) (r : Root p (j + 1)) : Fin p := by
  refine ⟨r.val / p ^ j, ?_⟩
  have hr := (mem_admissible_iff p (j + 1) r.val).1 r.property
  have h : r.val < p * p ^ j := by simpa only [pow_succ, mul_comm p (p ^ j)] using hr.1
  exact (Nat.div_lt_iff_lt_mul (pow_pos hp j)).2 h

/-- A bijection, not just an injection, between all roots and parent/digit pairs. -/
def rootStepEquiv (p j : ℕ) (hp : 0 < p) (hj : 0 < j) :
    Root p j × Fin p ≃ Root p (j + 1) where
  toFun x := childRoot p j hj x.1 x.2
  invFun r := (parentRoot p j hp hj r, lastRootDigit p j hp r)
  left_inv x := by
    have hr := ((mem_admissible_iff p j x.1.val).1 x.1.property).1
    apply Prod.ext
    · apply Subtype.ext
      exact child_remainder p x.1.val x.2.val j hr
    · apply Fin.ext
      exact child_quotient p x.1.val x.2.val j hp hr
  right_inv r := by
    apply Subtype.ext
    change r.val % p ^ j + (r.val / p ^ j) * p ^ j = r.val
    simpa only [mul_comm (r.val / p ^ j) (p ^ j)] using Nat.mod_add_div r.val (p ^ j)

theorem admissible_card_step (p j : ℕ) (hp : 0 < p) (hj : 0 < j) :
    (admissibleRoots p (j + 1)).card = (admissibleRoots p j).card * p := by
  have h := Fintype.card_congr (rootStepEquiv p j hp hj)
  simpa [Root] using h.symm

theorem admissible_card_one (p : ℕ) (hp : 2 < p) :
    (admissibleRoots p 1).card = 1 := by
  have h : admissibleRoots p 1 = {2} := by
    ext r
    rw [mem_admissible_iff, pow_one, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hm⟩
      rwa [Nat.mod_eq_of_lt hr] at hm
    · intro hr
      subst r
      exact ⟨hp, Nat.mod_eq_of_lt hp⟩
  rw [h, Finset.card_singleton]

theorem admissible_card_power (p n : ℕ) (hp : 2 < p) :
    (admissibleRoots p (n + 1)).card = p ^ n := by
  induction n with
  | zero => simpa using admissible_card_one p hp
  | succ n ih =>
      rw [admissible_card_step p (n + 1) (by omega) (by omega), ih, pow_succ]

/-- The square output is injective as a function of the new root digit. -/
theorem square_next_injective (p r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) :
    Function.Injective (fun t : Fin p =>
      (digit p ((r + t.val * p ^ j) ^ 2) j : ZMod p)) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(4 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_ofNat, Nat.cast_zero] using h
    have hm := nat_mod_eq_of_zmod_eq p 4 0 h'
    rw [Nat.mod_eq_of_lt (show 4 < p by omega), Nat.zero_mod] at hm
    omega
  intro a b hab
  change (digit p ((r + a.val * p ^ j) ^ 2) j : ZMod p) =
    (digit p ((r + b.val * p ^ j) ^ 2) j : ZMod p) at hab
  rw [square_digit_extension p r a.val j hp.pos hj hr,
      square_digit_extension p r b.val j hp.pos hj hr] at hab
  have he := add_left_cancel hab
  have hm : (4 : ZMod p) * ((a.val : ZMod p) - (b.val : ZMod p)) = 0 := by
    rw [mul_sub, he, sub_self]
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h4)
  apply Fin.ext
  have hd := nat_mod_eq_of_zmod_eq p a.val b.val ht
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hd

/-- Hence the square digit is a bijective label for the p children. -/
noncomputable def squareNextEquiv (p r j : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hj : 0 < j) (hr : r % p = 2) : Fin p ≃ ZMod p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : Fin p → ZMod p := fun t => (digit p ((r + t.val * p ^ j) ^ 2) j : ZMod p)
  have hi : Function.Injective f := square_next_injective p r j hp hp8 hj hr
  have hc : Fintype.card (Fin p) = Fintype.card (ZMod p) := by simp
  have hs : Function.Surjective f := by
    by_contra h
    have hlt := Fintype.card_lt_of_injective_not_surjective f hi h
    omega
  exact Equiv.ofBijective f ⟨hi, hs⟩

/-- Uniform conditional law for the offset under unrestricted next digits. -/
theorem uniform_offset_bound (p r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n + 2)) (c : ZMod p) :
    (Fintype.card {t : Fin p // offset p (r + t.val * p ^ (n + 2)) (n + 3) = c} : ℝ) /
      (p : ℝ) ≤ 4 / (p : ℝ) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hc : (Fintype.card {t : Fin p // offset p (r + t.val * p ^ (n + 2)) (n + 3) = c} : ℝ) ≤ 4 := by
    exact_mod_cast offset_fiber_bound p r n hp hp8 hr hv c
  exact div_le_div_of_nonneg_right hc hpR.le

/-- The four-preimage bound remains true when the allowed digits are restricted. -/
theorem restricted_offset_bound (p r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n + 2)) (c : ZMod p)
    (A : Finset (Fin p)) :
    (A.filter (fun t => offset p (r + t.val * p ^ (n + 2)) (n + 3) = c)).card ≤ 4 := by
  classical
  let B := A.filter (fun t => offset p (r + t.val * p ^ (n + 2)) (n + 3) = c)
  let f : ↥B → {t : Fin p // offset p (r + t.val * p ^ (n + 2)) (n + 3) = c} :=
    fun t => ⟨t.val, (Finset.mem_filter.mp t.property).2⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have hh := congrArg (fun x : {t : Fin p //
      offset p (r + t.val * p ^ (n + 2)) (n + 3) = c} => x.val) h
    exact hh
  have hc := Fintype.card_le_of_injective f hi
  have hB : B.card ≤ Fintype.card {t : Fin p // offset p (r + t.val * p ^ (n + 2)) (n + 3) = c} := by
    simpa using hc
  exact hB.trans (offset_fiber_bound p r n hp hp8 hr hv c)

/-- Embed old output positions into the extended prefix. -/
def oldIndex (j : ℕ) (i : Fin 2 × Fin j) : Fin 2 × Fin (j + 1) :=
  (i.1, ⟨i.2.val, by have h := i.2.isLt; omega⟩)

theorem oldIndex_injective (j : ℕ) : Function.Injective (oldIndex j) := by
  intro a b h
  apply Prod.ext
  · have hh := congrArg (fun x : Fin 2 × Fin (j + 1) => x.1) h
    exact hh
  · apply Fin.ext
    exact congrArg (fun x : Fin 2 × Fin (j + 1) => x.2.val) h

theorem old_output_unchanged (p r t j : ℕ) (hp : 0 < p) (i : Fin 2 × Fin j) :
    outputDigit p (r + t * p ^ j) (j + 1) (oldIndex j i) = outputDigit p r j i := by
  by_cases h : i.1.val = 0
  · simpa [outputDigit, oldIndex, h] using
      square_prefix_unchanged p r t i.2.val j hp i.2.isLt
  · simpa [outputDigit, oldIndex, h] using
      cube_prefix_unchanged p r t i.2.val j hp i.2.isLt

/-- A failed prefix can never become valid again. -/
theorem valid_child_prefix (p r t j : ℕ) (hp : 0 < p)
    (hv : valid p (r + t * p ^ j) (j + 1)) : valid p r j := by
  intro a b h
  apply oldIndex_injective j
  apply hv
  rw [old_output_unchanged p r t j hp a, old_output_unchanged p r t j hp b]
  exact h

/-- The actual occupied alphabet in the residue field. -/
def usedLabels (p r j : ℕ) : Finset (ZMod p) :=
  Finset.univ.image (fun i : Fin 2 × Fin j => (outputDigit p r j i : ZMod p))

theorem outputDigit_lt (p r j : ℕ) (hp : 0 < p) (i : Fin 2 × Fin j) :
    outputDigit p r j i < p := by
  unfold outputDigit
  exact digit_lt p _ _ hp

theorem outputLabel_injective (p r j : ℕ) (hp : 0 < p) (hv : valid p r j) :
    Function.Injective (fun i : Fin 2 × Fin j => (outputDigit p r j i : ZMod p)) := by
  letI : NeZero p := ⟨ne_of_gt hp⟩
  intro a b h
  apply hv
  have hm := nat_mod_eq_of_zmod_eq p (outputDigit p r j a) (outputDigit p r j b) h
  simpa only [Nat.mod_eq_of_lt (outputDigit_lt p r j hp a),
    Nat.mod_eq_of_lt (outputDigit_lt p r j hp b)] using hm

theorem usedLabels_card (p r j : ℕ) (hp : 0 < p) (hv : valid p r j) :
    (usedLabels p r j).card = 2 * j := by
  unfold usedLabels
  rw [Finset.card_image_of_injective _ (outputLabel_injective p r j hp hv)]
  simp

end Nice11
