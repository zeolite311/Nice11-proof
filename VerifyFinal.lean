import Nice11

/- This file is EXPECTED TO FAIL during stage 1. Do not weaken the theorem,
   insert a placeholder, or change Target.lean just to make this pass. -/
set_option warningAsError true

theorem final_acceptance : Nice11.Conjecture11 := Nice11.conjecture11

#print Nice11.Conjecture11
#print axioms final_acceptance
