import Nice11.LowerAsymptotic

/-! Final assembly, with the original frozen target unchanged. -/
namespace Nice11

/-- The original published Conjecture 11, with no additional hypotheses. -/
theorem conjecture11 : Conjecture11 := by
  intro ε hε
  obtain ⟨Nu,hu⟩ := conjecture11_upper ε hε
  obtain ⟨Nl,hl⟩ := conjecture11_lower ε hε
  refine ⟨max Nu Nl, ?_⟩
  intro p hp hprime hmod
  obtain ⟨hP,hR,hlo⟩ := hl p (le_trans (le_max_right Nu Nl) hp) hprime hmod
  have hhi := hu p (le_trans (le_max_left Nu Nl) hp) hprime hmod
  exact ⟨hP,hR,hlo,hhi⟩

end Nice11
