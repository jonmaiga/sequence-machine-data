import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047201.P2879902146348704375.correct : A047201.P2879902146348704375.Spec := by
  have hF0 : A047201.P2879902146348704375.f1 0 = 1 := by
    simp [A047201.P2879902146348704375.f1, SequenceMachineLib.rec_of_lt]
  have hF1 : A047201.P2879902146348704375.f1 1 = 1 := by
    simp [A047201.P2879902146348704375.f1, SequenceMachineLib.rec_of_lt]
  have hF2 : A047201.P2879902146348704375.f1 2 = 1 := by
    simp [A047201.P2879902146348704375.f1, SequenceMachineLib.rec_of_lt]
  have hF3 : A047201.P2879902146348704375.f1 3 = 1 := by
    simp [A047201.P2879902146348704375.f1, SequenceMachineLib.rec_of_lt]
  have hF4 : A047201.P2879902146348704375.f1 4 = 2 := by
    simp [A047201.P2879902146348704375.f1, SequenceMachineLib.rec_of_lt]
  have hEqF : ∀ n : ℕ, A047201.P2879902146348704375.f1 n =
      if n % 4 = 0 ∧ n ≠ 0 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n
        · rw [hF0]
          decide
        · rw [hF1]
          decide
        · rw [hF2]
          decide
        · rw [hF3]
          decide
        · rw [hF4]
          decide
      · have hn5 : 5 ≤ n := by omega
        have hlen : ([1, 1, 1, 1, 2] : List ℕ).length ≤ n := by simpa using hn5
        have hlt : n - 4 < n := by omega
        have hrec := SequenceMachineLib.rec_of_le ([1, 1, 1, 1, 2] : List ℕ)
          (fun n f1 => f1 (n - 4)) hlen
        have hL : A047201.P2879902146348704375.f1 n =
            A047201.P2879902146348704375.f1 (n - 4) := by
          simpa [A047201.P2879902146348704375.f1, hlt] using hrec
        rw [hL, ih (n - 4) hlt]
        have hmod : n % 4 = (n - 4) % 4 := by omega
        by_cases hc : n % 4 = 0 ∧ n ≠ 0
        · have hc1 : n % 4 = 0 := hc.1
          have hc2 : n ≠ 0 := hc.2
          have hc' : (n - 4) % 4 = 0 ∧ n - 4 ≠ 0 := by
            constructor
            · omega
            · omega
          simp [hc, hc']
        · have hc' : ¬ ((n - 4) % 4 = 0 ∧ n - 4 ≠ 0) := by
            rintro ⟨h1, h2⟩
            apply hc
            constructor
            · omega
            · omega
          simp [hc, hc']
  have keyNat : ∀ n : ℕ, A047201.P2879902146348704375.a n = n + 1 + n / 4 := by
    intro n
    induction n with
    | zero =>
      simp [A047201.P2879902146348704375.a, SequenceMachineLib.memo_apply, hF0]
    | succ n ih =>
      have hsucc : A047201.P2879902146348704375.a (n + 1) =
          A047201.P2879902146348704375.a n +
            A047201.P2879902146348704375.f1 (n + 1) := by
        simp only [A047201.P2879902146348704375.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsucc, ih, hEqF (n + 1)]
      by_cases hc : (n + 1) % 4 = 0
      · have hne : n + 1 ≠ 0 := by omega
        rw [if_pos ⟨hc, hne⟩]
        omega
      · have hcond : ¬ ((n + 1) % 4 = 0 ∧ n + 1 ≠ 0) := by
          intro h
          exact hc h.1
        rw [if_neg hcond]
        omega
  intro n
  have hfloor : ⌊((n : ℚ) + 4) / 4⌋ = ((n / 4 : ℕ) : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : 4 * (n / 4) ≤ n := by omega
      have h : ((4 * (n / 4) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hle
      push_cast at h
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    · have hlt2 : n < 4 * (n / 4) + 4 := by omega
      have h : (n : ℚ) < ((4 * (n / 4) + 4 : ℕ) : ℚ) := by exact_mod_cast hlt2
      push_cast at h
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
  have hRHS : A047201 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 4) / 4⌋ := by
    simp [A047201, A047201.P7922111329250007855.a]
  rw [hRHS, keyNat n, hfloor]
  push_cast
  ring
