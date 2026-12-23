import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n+∑[n]%3` -/
theorem A047231.P1645747734178137290.correct : A047231.P1645747734178137290.Spec := by
  have hform : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), j) % 3 =
      if n % 6 = 1 ∨ n % 6 = 4 then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Finset.sum_range_succ, Nat.add_mod, ih m (by omega)]
        have hc : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
          have hlt : m % 6 < 6 := Nat.mod_lt m (by omega)
          omega
        rcases hc with hc | hc | hc | hc | hc | hc <;> split_ifs <;> omega
  have key : ∀ n : ℕ, (P1645747734178137290.a n : ℤ) = P5841339266927411318.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · have hb0 : P5841339266927411318.a 0 = 0 := by
          have h0 : (0 : ℕ) < ([0, 3, 4, 6] : List ℤ).length := by decide
          have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) h0
          simpa [P5841339266927411318.a] using h
        have hb1 : P5841339266927411318.a 1 = 3 := by
          have h1 : (1 : ℕ) < ([0, 3, 4, 6] : List ℤ).length := by decide
          have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) h1
          simpa [P5841339266927411318.a] using h
        have hb2 : P5841339266927411318.a 2 = 4 := by
          have h2 : (2 : ℕ) < ([0, 3, 4, 6] : List ℤ).length := by decide
          have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) h2
          simpa [P5841339266927411318.a] using h
        have hb3 : P5841339266927411318.a 3 = 6 := by
          have h3 : (3 : ℕ) < ([0, 3, 4, 6] : List ℤ).length := by decide
          have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) h3
          simpa [P5841339266927411318.a] using h
        interval_cases n <;> simp [P1645747734178137290.a, P1645747734178137290.f1, Finset.sum_range_succ, hb0, hb1, hb2, hb3]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hb : P5841339266927411318.a (m + 4) = P5841339266927411318.a (m + 3) + P5841339266927411318.a (m + 1) - P5841339266927411318.a m := by
          have hlen : ([0, 3, 4, 6] : List ℤ).length ≤ m + 4 := Nat.le_add_left 4 m
          have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simp only [P5841339266927411318.a]
          rw [h]
          dsimp only
          simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, if_pos (show m + 3 < m + 4 by omega), if_pos (show m + 1 < m + 4 by omega), if_pos (show m < m + 4 by omega)]
        rw [hb, ← ih (m + 3) (by omega), ← ih (m + 1) (by omega), ← ih m (by omega)]
        simp only [P1645747734178137290.a, P1645747734178137290.f1, SequenceMachineLib.memo_apply, hform]
        push_cast
        have hc : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
          have hlt : m % 6 < 6 := Nat.mod_lt m (by omega)
          omega
        rcases hc with hc | hc | hc | hc | hc | hc <;> split_ifs <;> omega
  intro n
  have hsub : n + 1 - 1 = n := by omega
  simp only [A047231, hsub]
  exact key n
