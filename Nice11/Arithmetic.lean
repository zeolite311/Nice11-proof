import Nice11.Target

namespace Nice11

/-- Every digit is an element of the alphabet for a positive base. -/
theorem digit_lt (p n j : ℕ) (hp : 0 < p) : digit p n j < p := by
  unfold digit
  exact Nat.mod_lt _ hp

/-- The Euclidean-division identity behind the sample-space parameterization. -/
theorem root_decomposition (p r : ℕ) (hr : r % p = 2) :
    r = 2 + p * (r / p) := by
  have h := Nat.mod_add_div r p
  rw [hr] at h
  exact h.symm

/-- Algebraic expansion used in the next-offset multiplicity proof. -/
theorem carry_polynomial (r t s : ℤ) :
    (r + t*s)^3 - 3*(r+t*s)^2 - (r^3-3*r^2) =
      3*r*(r-2)*t*s + 3*(r-1)*t^2*s^2 + t^3*s^3 := by
  ring

/-- Finite fiber bound for an injective map plus one of finitely many corrections.
    The remaining arithmetic task is to construct these corrections for the actual offset. -/
theorem bounded_correction_fiber {T C G : Type*} [Fintype T] [Fintype C]
    [AddGroup G] (f : T → G) (correction : T → C) (embed : C → G)
    (hf : Function.Injective f) (target : G)
    [DecidablePred (fun t => f t + embed (correction t) = target)] :
    Fintype.card {t : T // f t + embed (correction t) = target} ≤ Fintype.card C := by
  apply Fintype.card_le_of_injective (fun t : {t : T //
    f t + embed (correction t) = target} => correction t.val)
  intro a b hab
  apply Subtype.ext
  apply hf
  have ha := a.property
  have hb := b.property
  change correction a.val = correction b.val at hab
  rw [hab] at ha
  exact add_right_cancel (ha.trans hb.symm)

end Nice11
