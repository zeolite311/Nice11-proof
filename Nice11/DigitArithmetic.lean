import Nice11.Arithmetic

/-! Stage 2: actual digit arithmetic and offset fibers. -/

namespace Nice11

-- Quotient translations by an exact multiple of the divisor.
theorem nat_div_shift (a b m : ℕ) (hm : 0 < m) :
    (a + b*m)/m = a/m + b := by
  first
  | exact Nat.add_mul_div_right a b hm
  | exact Nat.add_mul_div_left a b hm
  | exact?
  | rw [Nat.mul_comm b m]; exact?

theorem int_div_shift (a b m : ℤ) (hm : 0 < m) :
    (a + b*m)/m = a/m + b := by
  have hm' : m ≠ 0 := ne_of_gt hm
  first
  | exact Int.add_mul_ediv_right a b hm'
  | exact Int.add_mul_ediv_left a b hm'
  | exact?
  | rw [mul_comm b m]; exact?

theorem cast_mod_digit (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.mod_add_div a p)
  simpa using h

theorem cast_root_two (p r : ℕ) (hr : r % p = 2) : (r : ZMod p) = 2 := by
  have h := cast_mod_digit p r
  rw [hr] at h
  exact h.symm

theorem cast_digit_shift (p a b j : ℕ) (hp : 0 < p) :
    (digit p (a + b*p^j) j : ZMod p) = (digit p a j : ZMod p) + (b : ZMod p) := by
  simp only [digit, nat_div_shift a b (p^j) (pow_pos hp j), cast_mod_digit, Nat.cast_add]

theorem digit_add_high (p a b j : ℕ) (hp : 0 < p) :
    digit p (a + b*p^(j+1)) j = digit p a j := by
  have h : a + b*p^(j+1) = a + (b*p)*p^j := by rw [pow_succ]; ring
  unfold digit
  rw [h, nat_div_shift a (b*p) (p^j) (pow_pos hp j)]
  simp [Nat.add_mod]

theorem digit_add_above (p a b i j : ℕ) (hp : 0 < p) (hij : i < j) :
    digit p (a + b*p^j) i = digit p a i := by
  have hj : j = i+1+(j-(i+1)) := by omega
  have h : b*p^j = (b*p^(j-(i+1)))*p^(i+1) := by
    calc
      b*p^j = b*p^(i+1+(j-(i+1))) := by rw [← hj]
      _ = _ := by rw [pow_add]; ring
  rw [h, digit_add_high p a _ i hp]

/-- The actual square digit is affine in the next root digit. -/
theorem square_digit_extension (p r t j : ℕ) (hp : 0 < p) (hj : 0 < j)
    (hr : r % p = 2) :
    (digit p ((r+t*p^j)^2) j : ZMod p) = (digit p (r^2) j : ZMod p) + 4*(t : ZMod p) := by
  have h : (r+t*p^j)^2 = r^2 + (2*r*t+t^2*p^j)*p^j := by ring
  rw [h, cast_digit_shift p (r^2) _ j hp]
  push_cast
  rw [cast_root_two p r hr]
  simp [Nat.ne_of_gt hj] <;> ring

/-- The actual cube digit is affine in the same next root digit. -/
theorem cube_digit_extension (p r t j : ℕ) (hp : 0 < p) (hj : 0 < j)
    (hr : r % p = 2) :
    (digit p ((r+t*p^j)^3) j : ZMod p) = (digit p (r^3) j : ZMod p) + 12*(t : ZMod p) := by
  have h : (r+t*p^j)^3 = r^3 + (3*r^2*t+3*r*t^2*p^j+t^3*(p^j)^2)*p^j := by ring
  rw [h, cast_digit_shift p (r^3) _ j hp]
  push_cast
  rw [cast_root_two p r hr]
  simp [Nat.ne_of_gt hj] <;> ring

def offset (p r j : ℕ) : ZMod p :=
  (digit p (r^3) j : ZMod p) - 3*(digit p (r^2) j : ZMod p)

theorem affine_digit_pair (p r t j : ℕ) (hp : 0 < p) (hj : 0 < j)
    (hr : r % p = 2) :
    (digit p ((r+t*p^j)^3) j : ZMod p) =
      3*(digit p ((r+t*p^j)^2) j : ZMod p) + offset p r j := by
  rw [square_digit_extension p r t j hp hj hr, cube_digit_extension p r t j hp hj hr]
  unfold offset
  ring

theorem square_prefix_unchanged (p r t i j : ℕ) (hp : 0 < p) (hij : i < j) :
    digit p ((r+t*p^j)^2) i = digit p (r^2) i := by
  have h : (r+t*p^j)^2 = r^2 + (2*r*t+t^2*p^j)*p^j := by ring
  rw [h, digit_add_above p (r^2) _ i j hp hij]

theorem cube_prefix_unchanged (p r t i j : ℕ) (hp : 0 < p) (hij : i < j) :
    digit p ((r+t*p^j)^3) i = digit p (r^3) i := by
  have h : (r+t*p^j)^3 = r^3 + (3*r^2*t+3*r*t^2*p^j+t^3*(p^j)^2)*p^j := by ring
  rw [h, digit_add_above p (r^3) _ i j hp hij]

/-- A valid prefix of depth at least two cannot have zero second root digit. -/
theorem second_root_digit_nonzero (p r n : ℕ) (hp : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n+2)) : (r/p) % p ≠ 0 := by
  intro hz
  have hp0 : 0 < p := by omega
  have hq := Nat.mod_add_div (r/p) p
  rw [hz, zero_add] at hq
  have hR : r = 2 + (r/p/p)*p^(1+1) := by
    calc
      r = 2+p*(r/p) := root_decomposition p r hr
      _ = 2+p*(p*(r/p/p)) := congrArg (fun x : ℕ => 2+p*x) hq.symm
      _ = _ := by ring
  have hs : digit p (r^2) 1 = 0 := by
    calc
      digit p (r^2) 1 = digit p (2^2) 1 := by
        conv_lhs => rw [hR]
        exact square_prefix_unchanged p 2 (r/p/p) 1 (1+1) hp0 (by decide)
      _ = 0 := by
        unfold digit
        simp only [pow_one]
        change (4/p)%p = 0
        rw [Nat.div_eq_of_lt (show 4 < p by omega), Nat.zero_mod]
  have hc : digit p (r^3) 1 = 0 := by
    calc
      digit p (r^3) 1 = digit p (2^3) 1 := by
        conv_lhs => rw [hR]
        exact cube_prefix_unchanged p 2 (r/p/p) 1 (1+1) hp0 (by decide)
      _ = 0 := by
        unfold digit
        simp only [pow_one]
        change (8/p)%p = 0
        rw [Nat.div_eq_of_lt hp, Nat.zero_mod]
  let i : Fin 2 × Fin (n+2) := (0, ⟨1, by omega⟩)
  let j : Fin 2 × Fin (n+2) := (1, ⟨1, by omega⟩)
  have he : outputDigit p r (n+2) i = outputDigit p r (n+2) j := by
    simpa [outputDigit, i, j] using hs.trans hc.symm
  have hij := hv he
  have hbad := congrArg (fun x : Fin 2 × Fin (n+2) => x.1.val) hij
  norm_num [i, j] at hbad

/-- Exact integer correction between a difference of quotients and the quotient
    of a difference. Euclidean division is used, including for negative inputs. -/
def floorCorrection (a b m : ℤ) : ℤ := -((a % m - 3*(b % m))/m)

theorem floorCorrection_identity (a b m : ℤ) (hm : 0 < m) :
    a/m - 3*(b/m) = (a-3*b)/m + floorCorrection a b m := by
  have ha := Int.emod_add_mul_ediv a m
  have hb := Int.emod_add_mul_ediv b m
  have h : a-3*b = (a%m-3*(b%m)) + (a/m-3*(b/m))*m := by
    linear_combination -ha + 3*hb
  have hq := congrArg (fun x : ℤ => x/m) h
  rw [int_div_shift _ _ _ hm] at hq
  unfold floorCorrection
  omega

theorem floorCorrection_bounds (a b m : ℤ) (hm : 0 < m) :
    0 ≤ floorCorrection a b m ∧ floorCorrection a b m ≤ 3 := by
  have ha0 := Int.emod_nonneg a (ne_of_gt hm)
  have ha1 := Int.emod_lt_of_pos a hm
  have hb0 := Int.emod_nonneg b (ne_of_gt hm)
  have hb1 := Int.emod_lt_of_pos b hm
  let v : ℤ := a%m - 3*(b%m)
  have hlo : -3*m < v := by dsimp [v]; linarith
  have hhi : v < m := by dsimp [v]; linarith
  have hd := Int.emod_add_mul_ediv v m
  have hd0 := Int.emod_nonneg v (ne_of_gt hm)
  have hd1 := Int.emod_lt_of_pos v hm
  have hupper : v/m ≤ 0 := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ v/m by omega) (le_of_lt hm)
    nlinarith
  have hlower : -3 ≤ v/m := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show v/m ≤ -4 by omega) (le_of_lt hm)
    nlinarith
  change 0 ≤ -(v/m) ∧ -(v/m) ≤ 3
  omega

/-- The polynomial quotient whose residue varies injectively with the next digit. -/
def carryFloor (p r j : ℕ) : ℤ := ((r : ℤ)^3 - 3*(r : ℤ)^2)/(p : ℤ)^j

theorem digit_cast_int_quot (p a j : ℕ) :
    (digit p a j : ZMod p) = (((a : ℤ)/(p : ℤ)^j : ℤ) : ZMod p) := by
  have h : ((a/p^j : ℕ) : ℤ) = (a : ℤ)/(p : ℤ)^j := by norm_cast
  calc
    (digit p a j : ZMod p) = ((a/p^j : ℕ) : ZMod p) := cast_mod_digit p _
    _ = (((a/p^j : ℕ) : ℤ) : ZMod p) := by rw [Int.cast_natCast]
    _ = _ := congrArg (fun x : ℤ => (x : ZMod p)) h

theorem offset_correction (p r j : ℕ) (hp : 0 < p) :
    offset p r j = (carryFloor p r j : ZMod p) +
      (floorCorrection ((r : ℤ)^3) ((r : ℤ)^2) ((p : ℤ)^j) : ZMod p) := by
  have hm : 0 < (p : ℤ)^j := pow_pos (by exact_mod_cast hp) j
  have h := floorCorrection_identity ((r : ℤ)^3) ((r : ℤ)^2) ((p : ℤ)^j) hm
  have hh := congrArg (fun x : ℤ => (x : ZMod p)) h
  push_cast at hh
  unfold offset carryFloor
  rw [digit_cast_int_quot, digit_cast_int_quot]
  push_cast
  exact hh

/-- The carry residue has slope 6*(r/p) when the old depth is n+2. -/
theorem carry_floor_extension (p r t n : ℕ) (hp : 0 < p) (hr : r % p = 2) :
    (carryFloor p (r+t*p^(n+2)) (n+3) : ZMod p) =
      (carryFloor p r (n+3) : ZMod p) + 6*((r/p : ℕ) : ZMod p)*(t : ZMod p) := by
  let q : ℤ := (r/p : ℕ)
  have hrz : (r : ℤ) = 2+(p : ℤ)*q := by
    dsimp [q]
    exact_mod_cast root_decomposition p r hr
  let K : ℤ := 3*(r : ℤ)*q*(t : ℤ) +
    3*((r : ℤ)-1)*(t : ℤ)^2*(p : ℤ)*(p : ℤ)^n +
    (t : ℤ)^3*(p : ℤ)^3*((p : ℤ)^n)^2
  have he : ((r : ℤ)+(t : ℤ)*(p : ℤ)^(n+2))^3 -
      3*((r : ℤ)+(t : ℤ)*(p : ℤ)^(n+2))^2 =
      (r : ℤ)^3-3*(r : ℤ)^2 + K*(p : ℤ)^(n+3) := by
    dsimp [K]
    rw [pow_add (p : ℤ) n 2, pow_add (p : ℤ) n 3, hrz]
    ring
  have hm : 0 < (p : ℤ)^(n+3) := pow_pos (by exact_mod_cast hp) _
  unfold carryFloor
  push_cast
  rw [he, int_div_shift _ _ _ hm]
  push_cast
  have hdiv : ((r/p : ℕ) : ℤ) = (r : ℤ)/(p : ℤ) := by norm_cast
  have hdivZ : (((r : ℤ)/(p : ℤ) : ℤ) : ZMod p) = ((r/p : ℕ) : ZMod p) := by
    rw [← hdiv, Int.cast_natCast]
  dsimp [K, q]
  push_cast
  rw [cast_root_two p r hr]
  simp [hdivZ] <;> ring

/-- Equality in the residue ring implies equality of natural remainders. -/
theorem nat_mod_eq_of_zmod_eq (p a b : ℕ) [NeZero p]
    (h : (a : ZMod p) = (b : ZMod p)) : a % p = b % p := by
  have ha : (a : ZMod p).val = a % p := by
    first | exact ZMod.val_natCast a | exact ZMod.val_natCast p a | exact?
  have hb : (b : ZMod p).val = b % p := by
    first | exact ZMod.val_natCast b | exact ZMod.val_natCast p b | exact?
  exact ha.symm.trans ((congrArg (fun x : ZMod p => x.val) h).trans hb)

/-- Four-preimage bound for the actual offset, without any uniformity assumption.
    The old prefix has depth n+2 and is valid. All p next digits are counted,
    including those that would make the new prefix invalid. -/
theorem offset_fiber_bound (p r n : ℕ) (hp : Nat.Prime p) (hp8 : 8 < p)
    (hr : r % p = 2) (hv : valid p r (n+2)) (c : ZMod p) :
    Fintype.card {t : Fin p // offset p (r+t.val*p^(n+2)) (n+3) = c} ≤ 4 := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : 0 < p := hp.pos
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have h' : (↑(6 : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_ofNat, Nat.cast_zero] using h
    have hm := nat_mod_eq_of_zmod_eq p 6 0 h'
    rw [Nat.mod_eq_of_lt (show 6 < p by omega), Nat.zero_mod] at hm
    omega
  have hq : ((r/p : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have h' : ((r/p : ℕ) : ZMod p) = (↑(0 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_zero] using h
    have hm := nat_mod_eq_of_zmod_eq p (r/p) 0 h'
    rw [Nat.zero_mod] at hm
    exact second_root_digit_nonzero p r n hp8 hr hv hm
  have hslope : (6 : ZMod p)*((r/p : ℕ) : ZMod p) ≠ 0 := mul_ne_zero h6 hq
  let f (t : Fin p) : ZMod p := (carryFloor p (r+t.val*p^(n+2)) (n+3) : ZMod p)
  have hf : Function.Injective f := by
    intro a b hab
    change (carryFloor p (r+a.val*p^(n+2)) (n+3) : ZMod p) =
      (carryFloor p (r+b.val*p^(n+2)) (n+3) : ZMod p) at hab
    rw [carry_floor_extension p r a.val n hp0 hr,
        carry_floor_extension p r b.val n hp0 hr] at hab
    have he := add_left_cancel hab
    have hmul : (6 : ZMod p)*((r/p : ℕ) : ZMod p)*
        ((a.val : ZMod p)-(b.val : ZMod p)) = 0 := by
      rw [mul_sub, he, sub_self]
    have ht := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hslope)
    apply Fin.ext
    have hm := nat_mod_eq_of_zmod_eq p a.val b.val ht
    simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm
  let corr (t : Fin p) : ℤ := floorCorrection
    (((r : ℤ)+(t.val : ℤ)*(p : ℤ)^(n+2))^3)
    (((r : ℤ)+(t.val : ℤ)*(p : ℤ)^(n+2))^2) ((p : ℤ)^(n+3))
  have hcorr (t : Fin p) : 0 ≤ corr t ∧ corr t ≤ 3 := by
    exact floorCorrection_bounds _ _ _ (pow_pos (by exact_mod_cast hp0) _)
  let ci (t : Fin p) : Fin 4 := ⟨(corr t).toNat, by have h := hcorr t; omega⟩
  have hci (t : Fin p) : ((ci t).val : ZMod p) = (corr t : ZMod p) := by
    change ((corr t).toNat : ZMod p) = (corr t : ZMod p)
    exact ZMod.natCast_toNat p (hcorr t).1
  have ho (t : Fin p) : offset p (r+t.val*p^(n+2)) (n+3) =
      f t + ((ci t).val : ZMod p) := by
    rw [hci]
    dsimp [f, corr]
    have h := offset_correction p (r+t.val*p^(n+2)) (n+3) hp0
    push_cast at h
    exact h
  let g (t : {t : Fin p // offset p (r+t.val*p^(n+2)) (n+3) = c}) : Fin 4 := ci t.val
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply hf
    have ha := (ho a.val).symm.trans a.property
    have hb := (ho b.val).symm.trans b.property
    change ci a.val = ci b.val at hab
    rw [hab] at ha
    exact add_right_cancel (ha.trans hb.symm)
  calc
    _ ≤ Fintype.card (Fin 4) := Fintype.card_le_of_injective g hg
    _ = 4 := Fintype.card_fin 4

end Nice11
