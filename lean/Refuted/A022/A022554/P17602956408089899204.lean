-- n = 10000
import Prog.A022.A0225
import Mathlib.Tactic

open SequenceMachineLib

/-- A022554 sums floor(sqrt(k)). The program sums `floor(sqrt(k)) % 100`, so it adds 0 instead of 100 at k = 10000: it
gives 661650, the sequence is 661750. -/
theorem A022554.P17602956408089899204.incorrect : ¬ A022554.P17602956408089899204.Spec := by
  intro h
  have st : ∀ n, A022554.P17602956408089899204.a (n + 1)
      = A022554.P17602956408089899204.a n + A022554.P17602956408089899204.f1 (n + 1) :=
    fun n => Finset.sum_range_succ _ _
  have h1 := h (9999 + 1)
  have h0 := h 9999
  have s1 : Nat.sqrt (9999 + 1) = 100 := by decide +kernel
  have s0 : Nat.sqrt 9999 = 99 := by decide +kernel
  have z : A022554.P17602956408089899204.f1 (9999 + 1) = 0 := by
    rw [A022554.P17602956408089899204.f1, memo, s1]
  have r1 : A022554 (9999 + 1) = 661750 := by
    rw [A022554, A022554.P13549060750151666021.a, memo, s1, roundAway]; norm_num
  have r0 : A022554 9999 = 661650 := by
    rw [A022554, A022554.P13549060750151666021.a, memo, s0, roundAway]; norm_num
  rw [st, z, r1] at h1
  rw [r0] at h0
  omega
