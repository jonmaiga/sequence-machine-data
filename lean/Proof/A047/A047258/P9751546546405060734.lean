import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*ceil(n/3)+n` -/
theorem A047258.P9751546546405060734.correct : A047258.P9751546546405060734.Spec := by
  intro n
  have hceil : ∀ m : ℕ, ⌈(m : ℚ) / 3⌉ = (((m + 2) / 3 : ℕ) : ℤ) := by
    intro m
    set q := (m + 2) / 3 with hq
    have h1 : 3 * q ≤ m + 2 := by omega
    have h2 : m + 2 < 3 * q + 3 := by omega
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · have hℚ : (3 : ℚ) * (q : ℚ) ≤ (m : ℚ) + 2 := by exact_mod_cast h1
      push_cast
      linarith
    · have hle : m ≤ 3 * q := by omega
      have hℚ : (m : ℚ) ≤ 3 * (q : ℚ) := by exact_mod_cast hle
      push_cast
      linarith
  have hb0 : A047258.P9073791806533743364.a 0 = 0 := by
    have hlt : 0 < [(0 : ℤ), 4, 5, 6].length := by decide
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047258.P9073791806533743364.a] using h
  have hb1 : A047258.P9073791806533743364.a 1 = 4 := by
    have hlt : 1 < [(0 : ℤ), 4, 5, 6].length := by decide
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047258.P9073791806533743364.a] using h
  have hb2 : A047258.P9073791806533743364.a 2 = 5 := by
    have hlt : 2 < [(0 : ℤ), 4, 5, 6].length := by decide
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047258.P9073791806533743364.a] using h
  have hb3 : A047258.P9073791806533743364.a 3 = 6 := by
    have hlt : 3 < [(0 : ℤ), 4, 5, 6].length := by decide
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047258.P9073791806533743364.a] using h
  have main : ∀ n : ℕ, A047258.P9073791806533743364.a n =
      3 * ⌈(n : ℚ) / 3⌉ + (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hceil]
      · have hn4 : 4 ≤ n := by omega
        have hlen : [(0 : ℤ), 4, 5, 6].length ≤ n := by
          have hlen4 : [(0 : ℤ), 4, 5, 6].length = 4 := rfl
          omega
        have hrec : A047258.P9073791806533743364.a n =
            A047258.P9073791806533743364.a (n - 1) +
              A047258.P9073791806533743364.a (n - 3) -
              A047258.P9073791806533743364.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 4, 5, 6]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simpa [A047258.P9073791806533743364.a, show n - 1 < n by omega,
            show n - 3 < n by omega, show n - 4 < n by omega] using h
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        simp only [hceil]
        omega
  have hL : P9751546546405060734.a n = 3 * ⌈(n : ℚ) / 3⌉ + (n : ℤ) := rfl
  have hR : A047258 (n + 1) = A047258.P9073791806533743364.a n := rfl
  rw [hL, hR]
  exact (main n).symm
