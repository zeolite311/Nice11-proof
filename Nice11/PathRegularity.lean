import Nice11.PartitionRegularity

/-! Stage 5D2: uniform-depth sampling and path-independent partition families. -/

open scoped BigOperators
namespace Nice11
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-- Occupied labels for a fixed integer form a nested sequence. -/
theorem usedLabels_mono_depth (p r j l : ℕ) (hjl : j ≤ l) :
    usedLabels p r j ⊆ usedLabels p r l := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  let i' : Fin 2 × Fin l := (i.1, ⟨i.2.val, lt_of_lt_of_le i.2.isLt hjl⟩)
  exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hi⟩

/-- All shorter depths of a valid integer are valid. -/
theorem valid_mono_depth (p r j l : ℕ) (hjl : j ≤ l) (hv : valid p r l) :
    valid p r j := by
  intro a b h
  let e : Fin 2 × Fin j → Fin 2 × Fin l :=
    fun i => (i.1, ⟨i.2.val, lt_of_lt_of_le i.2.isLt hjl⟩)
  have he : e a = e b := hv (show outputDigit p r l (e a) = outputDigit p r l (e b) from h)
  apply Prod.ext
  · have hf := congrArg (fun i : Fin 2 × Fin l => i.1) he
    exact hf
  · apply Fin.ext
    exact congrArg (fun i : Fin 2 × Fin l => i.2.val) he

/-- A prefix and the full integer have exactly the same low output labels. -/
theorem usedLabels_mod_prefix (p r j : ℕ) (hp : 0 < p) :
    usedLabels p (r % p ^ j) j = usedLabels p r j := by
  have hr : r % p ^ j + (r / p ^ j) * p ^ j = r := by
    simpa only [mul_comm (r / p ^ j) (p ^ j)] using Nat.mod_add_div r (p ^ j)
  have h (i : Fin 2 × Fin j) : outputDigit p (r % p ^ j) j i = outputDigit p r j i := by
    by_cases hb : i.1.val = 0
    · have hh := square_prefix_unchanged p (r % p ^ j) (r / p ^ j) i.2.val j hp i.2.isLt
      rw [hr] at hh
      simpa only [outputDigit, hb, if_pos] using hh.symm
    · have hh := cube_prefix_unchanged p (r % p ^ j) (r / p ^ j) i.2.val j hp i.2.isLt
      rw [hr] at hh
      simpa only [outputDigit, if_neg hb] using hh.symm
  unfold usedLabels
  apply congrArg (fun f : Fin 2 × Fin j → ZMod p => Finset.univ.image f)
  funext i
  rw [h i]

/-- Real-valued indicator of the available labels. -/
def availableDigit (p r j : ℕ) (x : ZMod p) : ℝ :=
  if x ∈ usedLabels p r j then 0 else 1

theorem availableDigit_bounds (p r j : ℕ) (x : ZMod p) :
    0 ≤ availableDigit p r j x ∧ availableDigit p r j x ≤ 1 := by
  by_cases hx : x ∈ usedLabels p r j <;> simp [availableDigit, hx]

theorem availableDigit_mod_prefix (p r j : ℕ) (hp : 0 < p) :
    availableDigit p (r % p ^ j) j = availableDigit p r j := by
  funext x
  simp only [availableDigit, usedLabels_mod_prefix p r j hp]

/-- Exactly two labels are lost per depth on a valid path. -/
theorem availableDigit_l1 {p : ℕ} [NeZero p] (r j l : ℕ)
    (hjl : j ≤ l) (hv : valid p r l) :
    (∑ x : ZMod p, |availableDigit p r j x - availableDigit p r l x|) =
      (2 : ℝ) * ((l : ℝ) - (j : ℝ)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let A := usedLabels p r j
  let B := usedLabels p r l
  have hs : A ⊆ B := usedLabels_mono_depth p r j l hjl
  have hcA : A.card = 2 * j := usedLabels_card p r j hp (valid_mono_depth p r j l hjl hv)
  have hcB : B.card = 2 * l := usedLabels_card p r l hp hv
  have hpt (x : ZMod p) : |availableDigit p r j x - availableDigit p r l x| =
      if x ∈ B \ A then (1 : ℝ) else 0 := by
    change |(if x ∈ A then (0 : ℝ) else 1) - (if x ∈ B then (0 : ℝ) else 1)| =
      if x ∈ B \ A then (1 : ℝ) else 0
    by_cases ha : x ∈ A
    · have hb := hs ha
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb]
  calc
    _ = ∑ x : ZMod p, if x ∈ B \ A then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact hpt x
    _ = ((B \ A).card : ℝ) := by
      rw [← Finset.sum_filter]
      have he : (Finset.univ.filter fun x : ZMod p => x ∈ B \ A) = B \ A := by
        ext x; simp
      rw [he]
      simp
    _ = _ := by
      have hc := Finset.card_sdiff_add_card_eq_card hs
      have hcR : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hc
      rw [hcA, hcB] at hcR
      push_cast at hcR
      linarith

/-- At most m samples suffice, using spacing floor(p/m)+1. -/
theorem depth_sample_exists (p m j : ℕ) (hm : 0 < m) (hj : j ≤ p) :
    ∃ i : Fin m, i.val * (p / m + 1) ≤ j ∧
      j - i.val * (p / m + 1) < p / m + 1 := by
  let h := p / m + 1
  have hh : 0 < h := Nat.zero_lt_succ _
  have hmul : p < h * m := by
    have hrem := Nat.mod_lt p hm
    have he := Nat.mod_add_div p m
    dsimp [h]
    rw [Nat.mul_comm m (p / m)] at he
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hi : j / h < m := by
    apply (Nat.div_lt_iff_lt_mul hh).2
    simpa [Nat.mul_comm] using lt_of_le_of_lt hj hmul
  refine ⟨⟨j / h, hi⟩, ?_, ?_⟩
  · exact Nat.div_mul_le_self j h
  · change j - j / h * h < h
    have he := Nat.mod_add_div j h
    have hr := Nat.mod_lt j hh
    rw [Nat.mul_comm h (j / h)] at he
    omega

/-- The spacing is uniformly small in units of p. -/
theorem depth_sample_spacing (p m : ℕ) (hm : 0 < m) (hmp : m ≤ p) :
    ((p / m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (p : ℝ) := by
  have hd := Nat.div_mul_le_self p m
  have h : (p / m + 1) * m ≤ 2 * p := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact_mod_cast h

/-- Every valid path is close to a bounded sample family, uniformly in p. -/
theorem path_sample_close {p : ℕ} [NeZero p] (r k m : ℕ)
    (hk : k ≤ p) (hm : 0 < m) (hmp : m ≤ p) (hv : valid p r k)
    (δ ε : ℝ) (hδ : 0 < δ)
    (hsmall : 4 * (2 / δ + 1 / δ ^ 2) ≤ (m : ℝ) * (ε / 2)) :
    ∀ j : Fin (k + 1), ∃ i : Fin m,
      (2 / δ + 1 / δ ^ 2) * (∑ x : ZMod p,
        |availableDigit p r j.val x -
          availableDigit p r (min k (i.val * (p / m + 1))) x|) / (p : ℝ) ≤ ε / 2 := by
  intro j
  have hjk : j.val ≤ k := by have := j.isLt; omega
  obtain ⟨i, hi, hd⟩ := depth_sample_exists p m j.val hm (hjk.trans hk)
  refine ⟨i, ?_⟩
  rw [min_eq_right (hi.trans hjk)]
  have hl := availableDigit_l1 r (i.val * (p / m + 1)) j.val hi (valid_mono_depth p r j.val k hjk hv)
  have he : (∑ x : ZMod p, |availableDigit p r j.val x -
      availableDigit p r (i.val * (p / m + 1)) x|) =
      (2 : ℝ) * ((j.val : ℝ) - ((i.val * (p / m + 1) : ℕ) : ℝ)) := by
    simpa only [abs_sub_comm] using hl
  rw [he]
  let L : ℝ := 2 / δ + 1 / δ ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hpR : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdist : (j.val : ℝ) - ((i.val * (p / m + 1) : ℕ) : ℝ) ≤
      ((p / m + 1 : ℕ) : ℝ) := by
    have hnat : j.val ≤ i.val * (p / m + 1) + (p / m + 1) := by omega
    have hreal : (j.val : ℝ) ≤ ((i.val * (p / m + 1) : ℕ) : ℝ) + ((p / m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hspace := depth_sample_spacing p m hm hmp
  apply (div_le_iff₀ hpR).2
  change L * (2 * ((j.val : ℝ) - ((i.val * (p / m + 1) : ℕ) : ℝ))) ≤ ε / 2 * (p : ℝ)
  have hscaled : L * (2 * ((j.val : ℝ) - ((i.val * (p / m + 1) : ℕ) : ℝ))) * (m : ℝ) ≤
      (ε / 2 * (p : ℝ)) * (m : ℝ) := by
    calc
      _ ≤ L * (2 * ((p / m + 1 : ℕ) : ℝ)) * (m : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 2)) hL) hmR.le
      _ = (2 * L) * (((p / m + 1 : ℕ) : ℝ) * (m : ℝ)) := by ring
      _ ≤ (2 * L) * (2 * (p : ℝ)) := mul_le_mul_of_nonneg_left hspace (by positivity)
      _ = (4 * L) * (p : ℝ) := by ring
      _ ≤ ((m : ℝ) * (ε / 2)) * (p : ℝ) := mul_le_mul_of_nonneg_right hsmall hpR.le
      _ = _ := by ring
  apply le_of_not_gt
  intro hbad
  have hpos := mul_pos (sub_pos.mpr hbad) hmR
  nlinarith only [hscaled, hpos]

/-- A deterministic family generated by at most n insertions. -/
def frequencyFamily (p : ℕ) [NeZero p] : ℕ → Finset (Finset (ZMod p))
  | 0 => {∅}
  | n + 1 => frequencyFamily p n ∪
      ((Finset.univ : Finset (ZMod p)).product (frequencyFamily p n)).image
        (fun a => insert a.1 a.2)

theorem frequencyFamily_mem {p : ℕ} [NeZero p] (n : ℕ) (S : Finset (ZMod p)) :
    S ∈ frequencyFamily p n ↔ S.card ≤ n := by
  induction n generalizing S with
  | zero => simp [frequencyFamily]
  | succ n ih =>
    simp only [frequencyFamily, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨⟨a, T⟩, hT, hEq⟩)
      · exact ((ih S).1 h).trans (Nat.le_succ n)
      · change insert a T = S at hEq
        rw [← hEq]
        have hmem : T ∈ frequencyFamily p n := (Finset.mem_product.mp hT).2
        exact (Finset.card_insert_le a T).trans (Nat.succ_le_succ ((ih T).1 hmem))
    · intro hS
      by_cases hle : S.card ≤ n
      · exact Or.inl ((ih S).2 hle)
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hne
        right
        refine ⟨(a, S.erase a), ?_, ?_⟩
        · apply Finset.mem_product.mpr
          refine ⟨Finset.mem_univ a, (ih (S.erase a)).2 ?_⟩
          change (S.erase a).card ≤ n
          have hc : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
          omega
        · exact Finset.insert_erase ha

theorem frequencyFamily_card {p : ℕ} [NeZero p] (n : ℕ) :
    (frequencyFamily p n).card ≤ (p + 1) ^ n := by
  induction n with
  | zero => simp [frequencyFamily]
  | succ n ih =>
    let F := frequencyFamily p n
    let A := (Finset.univ : Finset (ZMod p)).product F
    let f : ZMod p × Finset (ZMod p) → Finset (ZMod p) := fun a => insert a.1 a.2
    change (F ∪ A.image f).card ≤ (p + 1) ^ (n + 1)
    have hA : A.card = p * F.card := by simp [A, ZMod.card]
    calc
      _ ≤ F.card + (A.image f).card := Finset.card_union_le _ _
      _ ≤ F.card + A.card := Nat.add_le_add_left Finset.card_image_le _
      _ = (p + 1) * F.card := by rw [hA]; ring
      _ ≤ (p + 1) * (p + 1) ^ n := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- Main path regularity theorem: the net and budgets precede all p and all roots.
The same q is used for every path at a given p. The family is polynomial in p. -/
theorem uniform_path_regular_family (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : Finset ℂ, ∃ n N : ℕ,
      ∀ (p : ℕ) [NeZero p], N ≤ p →
        ∃ q : ZMod p → ZMod p → ↥C,
          (frequencyFamily p n).card ≤ (p + 1) ^ n ∧
          ∀ (r k : ℕ), k ≤ p → valid p r k →
            ∃ S ∈ frequencyFamily p n,
              (Finset.univ.image (selectedPartition q S)).card ≤ (C.card + 1) ^ n ∧
              ∀ (j : ℕ), j ≤ k → ∀ a : ZMod p,
                ‖fourierCoeff (fun x => (partitionResidual (selectedPartition q S)
                    (availableDigit p (r % p ^ j) j) δ x : ℂ)) a‖ ≤ ε := by
  let L : ℝ := 2 / δ + 1 / δ ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨m, hm0⟩ := exists_nat_gt (4 * L / (ε / 2) + 1)
  have he2 : 0 < ε / 2 := by positivity
  have hm : 0 < m := by
    have hpos : 0 ≤ 4 * L / (ε / 2) := by positivity
    have hmR : 0 < (m : ℝ) := by linarith only [hm0, hpos]
    exact_mod_cast hmR
  have hsmall : 4 * L ≤ (m : ℝ) * (ε / 2) := by
    have hlt : 4 * L / (ε / 2) < (m : ℝ) := by linarith
    exact ((div_lt_iff₀ he2).mp hlt).le
  have hκ : 0 < (ε * δ / 8) ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / (ε * δ / 8) ^ 2)
  have hbudget : (m : ℝ) < (n : ℝ) * (ε * δ / 8) ^ 2 := (div_lt_iff₀ hκ).mp hn
  obtain ⟨C, hC, hnet⟩ := finiteCharacterNet (ε * δ / 4) (by positivity)
  refine ⟨C, n, m, ?_⟩
  intro p inst hp
  obtain ⟨q, hq⟩ := character_quantization C (ε * δ / 4) hnet (p := p)
  refine ⟨q, frequencyFamily_card n, ?_⟩
  intro r k hk hv
  let u : Fin (k + 1) → ZMod p → ℝ := fun j => availableDigit p r j.val
  let v : Fin m → ZMod p → ℝ := fun i => availableDigit p r (min k (i.val * (p / m + 1)))
  have hu : ∀ j x, 0 ≤ u j x ∧ u j x ≤ 1 := fun j x => availableDigit_bounds p r j.val x
  have hv' : ∀ i x, 0 ≤ v i x ∧ v i x ≤ 1 := fun i x => availableDigit_bounds p r _ x
  obtain ⟨S, hS, hreg⟩ := finite_family_fourier_regular q (fun c : ↥C => (c : ℂ)) v δ ε hδ hε hv' hq
    (fun c => (hC c c.property).trans (by norm_num)) n (by simpa using hbudget)
  have hclose : ∀ j : Fin (k + 1), ∃ i : Fin m,
      (2 / δ + 1 / δ ^ 2) * (∑ x, |u j x - v i x|) / (p : ℝ) ≤ ε / 2 :=
    path_sample_close r k m hk hm hp hv δ ε hδ hsmall
  have hall := regularity_from_samples q S u v δ ε hδ hu hv' hreg hclose
  refine ⟨S, (frequencyFamily_mem n S).2 hS, ?_, ?_⟩
  · calc
      _ ≤ Fintype.card (↥S → ↥C) := Finset.card_le_univ _
      _ = Fintype.card ↥C ^ S.card := by simp only [Fintype.card_fun, Fintype.card_coe]
      _ ≤ (C.card + 1) ^ n := by
        rw [Fintype.card_coe]
        exact (Nat.pow_le_pow_left (Nat.le_succ C.card) S.card).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hS)
  · intro j hj a
    rw [availableDigit_mod_prefix p r j (Nat.pos_of_ne_zero (NeZero.ne p))]
    exact hall ⟨j, by omega⟩ a

end
end Nice11
