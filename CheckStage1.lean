import Nice11

-- Small environment check (not a proof of the conjecture).
#eval 1 + 1
example : Nice11.digit 10 (69 ^ 2) 0 = 1 := by decide
example : Nice11.digit 10 (69 ^ 3) 0 = 9 := by decide
example : Nice11.digit 13 (2 ^ 3) 1 = 0 := by decide
example : (Nice11.admissibleRoots 13 2).card = 13 := by decide

#print Nice11.Conjecture11
#print Nice11.probability
#print Nice11.randomPrediction
#print axioms Nice11.carry_polynomial
#print axioms Nice11.bounded_correction_fiber
#print axioms Nice11.weighted_event_bound
#print axioms Nice11.row_normalization
#print axioms Nice11.propagate_total_le
#print axioms Nice11.projection_energy
