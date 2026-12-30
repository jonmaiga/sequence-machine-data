-- n = 10
import Prog.A051.A0511
import Proof.A051.A051191
import Mathlib.Tactic

/-- A051191(n) = 2^(2^n-2) from n = 1, so 2^(2^(n+1)-2) with n from 0. The program has the digital root of n in place
of n: they are the same up to 9, and the digital root of 10 is 1. At 10 it gives 4^2/4 = 4, the sequence is 2^2046. -/
theorem A051191.P17608971715102057403.incorrect : ¬ A051191.P17608971715102057403.Spec := by
  intro h
  have at10 := h 10
  have program : A051191.P17608971715102057403.a 10 = 4 := by
    simp only [A051191.P17608971715102057403.a, SequenceMachineLib.memo_apply, SequenceMachineLib.digitalRoot]
    norm_num
  rw [program, A051191.anchor] at at10
  norm_num at at10
  have larger : (2 : ℚ) ^ 2 < 2 ^ 2046 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rw [← at10] at larger
  norm_num at larger
