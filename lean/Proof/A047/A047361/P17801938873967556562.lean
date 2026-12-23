import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=7` -/
theorem A047361.P17801938873967556562.correct : A047361.P17801938873967556562.Spec := by
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = ((k / 4 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have h1 : 4 * (k / 4) ≤ k := by omega
    have h2 : k < 4 * (k / 4 + 1) := by omega
    have h1' : (4 : ℚ) * ((k / 4 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
    have h2' : (k : ℚ) < 4 * (((k / 4 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
    constructor
    · have hle : ((k / 4 : ℕ) : ℚ) ≤ (k : ℚ) / 4 := by linarith
      exact_mod_cast hle
    · have hlt : (k : ℚ) / 4 < ((k / 4 : ℕ) : ℚ) + 1 := by linarith
      exact_mod_cast hlt
  have key : ∀ n : ℕ, P17801938873967556562.a n = (n : ℤ) + 3 * ⌊(n : ℚ) / 4⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hfloor n]
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [P17801938873967556562.a, SequenceMachineLib.rec_of_lt]
      · have hn5 : 5 ≤ n := by omega
        have hstep : P17801938873967556562.a n =
            P17801938873967556562.a (n - 1) + P17801938873967556562.a (n - 4) -
              P17801938873967556562.a (n - 5) := by
          have hlen : ([0, 1, 2, 3, 7] : List ℤ).length = 5 := rfl
          have hle : ([0, 1, 2, 3, 7] : List ℤ).length ≤ n := by
            rw [hlen]
            exact hn5
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hle
          simp [show n - 1 < n by omega, show n - 4 < n by omega,
            show n - 5 < n by omega] at h
          exact h
        rw [hstep, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega),
          hfloor (n - 1), hfloor (n - 4), hfloor (n - 5)]
        omega
  simp only [A047361, A047361.P13751878751282116356.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  exact key n
