import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((a(n-1)+3)/7+n)` with `a(0)=0` -/
theorem A047303.P17679188508666315142.correct : A047303.P17679188508666315142.Spec := by
  have hBform : ∀ n, A047303.P14416991591289247689.a n = (n : ℤ) + (((n + 1) / 6 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 7
      · interval_cases n <;> simp [A047303.P14416991591289247689.a, SequenceMachineLib.rec_of_lt]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
        have hle : ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length ≤ m + 7 := by
          show 7 ≤ m + 7
          omega
        have hrec : A047303.P14416991591289247689.a (m + 7) =
            A047303.P14416991591289247689.a (m + 6) + A047303.P14416991591289247689.a (m + 1) -
              A047303.P14416991591289247689.a m := by
          have e1 : m + 7 - 1 = m + 6 := by omega
          have e2 : m + 7 - 6 = m + 1 := by omega
          have e3 : m + 7 - 7 = m := by omega
          simp only [A047303.P14416991591289247689.a]
          rw [SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 4, 6, 7] : List ℤ) _ hle]
          simp [e1, e2, e3]
        rw [hrec, ih (m + 6) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        push_cast
        omega
  have hmain : ∀ n, P17679188508666315142.a n = A047303.P14416991591289247689.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 1
      · interval_cases n
        simp [P17679188508666315142.a, A047303.P14416991591289247689.a, SequenceMachineLib.rec_of_lt]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hle : ([0] : List ℤ).length ≤ m + 1 := by
          show 1 ≤ m + 1
          omega
        have hrec : P17679188508666315142.a (m + 1) =
            ⌊(P17679188508666315142.a m + 3 : ℚ) / 7 + ((m + 1 : ℕ) : ℚ)⌋ := by
          simp only [P17679188508666315142.a]
          rw [SequenceMachineLib.rec_of_le ([0] : List ℤ) _ hle]
          simp
        have h1 : 7 * (((m + 1 : ℕ) : ℤ) + ((((m + 1) + 1) / 6 : ℕ) : ℤ)) ≤
            ((m : ℤ) + (((m + 1) / 6 : ℕ) : ℤ)) + 3 + 7 * ((m + 1 : ℕ) : ℤ) := by omega
        have h2 : ((m : ℤ) + (((m + 1) / 6 : ℕ) : ℤ)) + 3 + 7 * ((m + 1 : ℕ) : ℤ) <
            7 * (((m + 1 : ℕ) : ℤ) + ((((m + 1) + 1) / 6 : ℕ) : ℤ)) + 7 := by omega
        rw [hrec, ih m (by omega), hBform m, hBform (m + 1), Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · have h1q : ((7 * (((m + 1 : ℕ) : ℤ) + ((((m + 1) + 1) / 6 : ℕ) : ℤ)) : ℤ) : ℚ) ≤
              ((((m : ℤ) + (((m + 1) / 6 : ℕ) : ℤ)) + 3 + 7 * ((m + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
            exact_mod_cast h1
          push_cast at h1q
          push_cast
          linarith
        · have h2q : ((((m : ℤ) + (((m + 1) / 6 : ℕ) : ℤ)) + 3 + 7 * ((m + 1 : ℕ) : ℤ) : ℤ) : ℚ) <
              ((7 * (((m + 1 : ℕ) : ℤ) + ((((m + 1) + 1) / 6 : ℕ) : ℤ)) + 7 : ℤ) : ℚ) := by
            exact_mod_cast h2
          push_cast at h2q
          push_cast
          linarith
  intro n
  rw [hmain n]
  simp [A047303]
