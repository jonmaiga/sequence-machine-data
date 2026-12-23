import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4^and(1, n+1)]+n` -/
theorem A047288.P17015318836529088454.correct : A047288.P17015318836529088454.Spec := by
  intro n
  have hf : ∀ j, P17015318836529088454.f1 j = 4 ^ ((j + 1) % 2) := by
    intro j
    simp [P17015318836529088454.f1]
  have hfval : ∀ j, P17015318836529088454.f1 j = if j % 2 = 0 then 4 else 1 := by
    intro j
    rw [hf j]
    by_cases h : j % 2 = 0
    · have h1 : (j + 1) % 2 = 1 := by omega
      rw [if_pos h, h1]
      norm_num
    · have hj : j % 2 = 1 := by omega
      have h2 : (j + 1) % 2 = 0 := by omega
      rw [if_neg h, h2]
      norm_num
  have hsumcand : ∀ k, (∑ j ∈ Finset.range (k + 1), P17015318836529088454.f1 j) + k = 2 * k + 4 + 3 * (k / 2) := by
    intro k
    induction k with
    | zero => simp [hfval]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      by_cases h : (k + 1) % 2 = 0
      · have hf1 : P17015318836529088454.f1 (k + 1) = 4 := by
          rw [hfval (k + 1), if_pos h]
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        rw [hf1, hdiv]
        omega
      · have hf1 : P17015318836529088454.f1 (k + 1) = 1 := by
          rw [hfval (k + 1), if_neg h]
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        rw [hf1, hdiv]
        omega
  have hb0 : A047288.P5430313875407042524.a 0 = 4 := by
    have h0 := SequenceMachineLib.rec_of_lt [(4 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := 0) (by simp)
    simpa [A047288.P5430313875407042524.a] using h0
  have hb_step : ∀ m, 1 ≤ m → A047288.P5430313875407042524.a m = (7 * (m + 1) : ℤ) - A047288.P5430313875407042524.a (m - 1) - 4 := by
    intro m hm
    have hlt : m - 1 < m := by omega
    have hle : [(4 : ℤ)].length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le [(4 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := m) hle
    simpa [A047288.P5430313875407042524.a, hlt] using h
  have hb : ∀ m, A047288.P5430313875407042524.a m = 2 * (m : ℤ) + 4 + 3 * (((m / 2 : ℕ)) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm0 : m = 0
    · subst hm0
      rw [hb0]
      norm_num
    · have hmpos : 1 ≤ m := by omega
      have ihk := ih (m - 1) (by omega)
      have hmZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hmZ] at ihk
      have hstep := hb_step m hmpos
      rw [hstep, ihk]
      have hdivN : m / 2 + (m - 1) / 2 = m - 1 := by omega
      have hdivZ : (((m / 2 : ℕ)) : ℤ) + ((((m - 1) / 2 : ℕ)) : ℤ) = (((m - 1 : ℕ)) : ℤ) := by exact_mod_cast hdivN
      rw [hmZ] at hdivZ
      linarith [hdivZ]
  have hcand : P17015318836529088454.a n = 2 * n + 4 + 3 * (n / 2) := by
    simpa [P17015318836529088454.a] using hsumcand n
  have hA : A047288 (n + 1) = A047288.P5430313875407042524.a n := by
    simp [A047288]
  rw [hcand, hA, hb n]
  push_cast
  ring
