-- n = 32
import Prog.A076.A0761
import Mathlib.Tactic

open SequenceMachineLib

/-- A076113(n) = n^(n*(n-1)/2). The program takes the sum 0+...+n `% 512`, and 0+...+32 = 528: at 32 it gives
32^(16-32), which is not an integer. -/
theorem A076113.P4956917493715842239.incorrect : ¬ A076113.P4956917493715842239.Spec := by
  intro h
  have := h 32
  have e : (∑ j ∈ Finset.range (32 + 1), j) % 512 = 16 := by decide +kernel
  simp only [A076113.P4956917493715842239.a, A076113.P4956917493715842239.f1, memo, e] at this
  generalize A076113 32 = z at this
  norm_num at this
  have h1 : (0 : ℚ) < z := by rw [← this]; norm_num
  have h2 : (z : ℚ) < 1 := by rw [← this]; norm_num
  have h1' : 0 < z := by exact_mod_cast h1
  have h2' : z < 1 := by exact_mod_cast h2
  omega
