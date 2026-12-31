-- n = 5898
import Prog.A028.A0288
import Mathlib.Tactic

open SequenceMachineLib

private theorem a028897_step (n : ℕ) (hn : 0 < n) :
    A028897.P7904796263948260869.a n = 2 * A028897.P7904796263948260869.a (n / 10) + n % 10 := by
  have e : (⌊(n : ℚ) / 10⌋).toNat = n / 10 := by
    rw [show (n : ℚ) / 10 = (n : ℚ) / ((10 : ℕ) : ℚ) by norm_num, Rat.floor_natCast_div_natCast]
    exact Int.toNat_natCast _
  conv_lhs => rw [A028897.P7904796263948260869.a, rec_of_le _ _ (by simp; omega)]
  simp only [e]
  rw [ite_eq_left (by omega)]
  rfl

/-- A028897 reads the digits of n in base 2: 5898 gives 5*8 + 8*4 + 9*2 + 8 = 98. The program ends with `% 98`, so it
stays below 98 whatever the sequences in it are. -/
theorem A028897.P12288055906248152063.incorrect : ¬ A028897.P12288055906248152063.Spec := by
  intro h
  have := h 5898
  have l : A028897.P12288055906248152063.a 5898 < 98 := Int.tmod_lt_of_pos _ (by norm_num)
  have r : A028897 5898 = 98 := by
    have z : A028897.P7904796263948260869.a 0 = 0 := by simp [A028897.P7904796263948260869.a, rec_of_lt]
    simp only [A028897]
    rw [a028897_step _ (by norm_num), show 5898 / 10 = 589 by norm_num, a028897_step _ (by norm_num),
      show 589 / 10 = 58 by norm_num, a028897_step _ (by norm_num), show 58 / 10 = 5 by norm_num,
      a028897_step _ (by norm_num), show 5 / 10 = 0 by norm_num, z]
    norm_num
  omega
