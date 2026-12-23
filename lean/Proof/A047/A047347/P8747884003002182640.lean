import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%n]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047347.P8747884003002182640.correct : A047347.P8747884003002182640.Spec := by
  have hF0 : P8747884003002182640.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 3] (fun n f1 => f1 (n - 3) % n) (n := 0) (by simp)
    simpa [P8747884003002182640.f1] using h
  have hF1 : P8747884003002182640.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 3] (fun n f1 => f1 (n - 3) % n) (n := 1) (by simp)
    simpa [P8747884003002182640.f1] using h
  have hF2 : P8747884003002182640.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 3] (fun n f1 => f1 (n - 3) % n) (n := 2) (by simp)
    simpa [P8747884003002182640.f1] using h
  have hF3 : P8747884003002182640.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 3, 3] (fun n f1 => f1 (n - 3) % n) (n := 3) (by simp)
    simpa [P8747884003002182640.f1] using h
  have hB0 : A047347.P7840429224213069562.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047347.P7840429224213069562.a] using h
  have hB1 : A047347.P7840429224213069562.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047347.P7840429224213069562.a] using h
  have hB2 : A047347.P7840429224213069562.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047347.P7840429224213069562.a] using h
  have hB3 : A047347.P7840429224213069562.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047347.P7840429224213069562.a] using h
  have hFrec : ∀ n : ℕ, 4 ≤ n → P8747884003002182640.f1 n = P8747884003002182640.f1 (n - 3) % n := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 3, 3] (fun n f1 => f1 (n - 3) % n) (n := n) (by simpa using hn)
    simpa [P8747884003002182640.f1, hlt] using h
  have hBrec : ∀ n : ℕ, 4 ≤ n → A047347.P7840429224213069562.a n = A047347.P7840429224213069562.a (n - 1) + A047347.P7840429224213069562.a (n - 3) - A047347.P7840429224213069562.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [A047347.P7840429224213069562.a, h1, h3, h4] using h
  have hF_bound : ∀ k : ℕ, P8747884003002182640.f1 k ≤ 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hF0, hF1, hF2, hF3]
      · push_neg at hk
        calc P8747884003002182640.f1 k = P8747884003002182640.f1 (k - 3) % k := hFrec k hk
          _ ≤ P8747884003002182640.f1 (k - 3) := Nat.mod_le _ _
          _ ≤ 3 := IH (k - 3) (by omega)
  have hFstep : ∀ n : ℕ, 4 ≤ n → P8747884003002182640.f1 n = P8747884003002182640.f1 (n - 3) := by
    intro n hn
    have hlt : P8747884003002182640.f1 (n - 3) < n := by
      have hb := hF_bound (n - 3)
      omega
    rw [hFrec n hn, Nat.mod_eq_of_lt hlt]
  have hAstep : ∀ m : ℕ, 1 ≤ m → P8747884003002182640.a m = P8747884003002182640.a (m - 1) + P8747884003002182640.f1 m := by
    intro m hm
    have e : m - 1 + 1 = m := by omega
    simp only [A047347.P8747884003002182640.a, SequenceMachineLib.memo_apply, e]
    rw [Finset.sum_range_succ]
  have ha0 : P8747884003002182640.a 0 = 0 := by
    simp [A047347.P8747884003002182640.a, Finset.sum_range_succ, hF0]
  have ha1 : P8747884003002182640.a 1 = 1 := by
    simp [A047347.P8747884003002182640.a, Finset.sum_range_succ, hF0, hF1]
  have ha2 : P8747884003002182640.a 2 = 4 := by
    simp [A047347.P8747884003002182640.a, Finset.sum_range_succ, hF0, hF1, hF2]
  have ha3 : P8747884003002182640.a 3 = 7 := by
    simp [A047347.P8747884003002182640.a, Finset.sum_range_succ, hF0, hF1, hF2, hF3]
  have key : ∀ n : ℕ, (P8747884003002182640.a n : ℤ) = A047347.P7840429224213069562.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
      · push_neg at hn
        have hBn := hBrec n hn
        have hAn : P8747884003002182640.a n = P8747884003002182640.a (n - 1) + P8747884003002182640.f1 n := hAstep n (by omega)
        have hA3 : P8747884003002182640.a (n - 3) = P8747884003002182640.a (n - 4) + P8747884003002182640.f1 (n - 3) := by
          have htmp := hAstep (n - 3) (by omega)
          have e : n - 3 - 1 = n - 4 := by omega
          rwa [e] at htmp
        have hFn : P8747884003002182640.f1 n = P8747884003002182640.f1 (n - 3) := hFstep n hn
        have h1 := IH (n - 1) (by omega)
        have h3 := IH (n - 3) (by omega)
        have h4 := IH (n - 4) (by omega)
        have hAn_int : (P8747884003002182640.a n : ℤ) = (P8747884003002182640.a (n - 1) : ℤ) + (P8747884003002182640.f1 n : ℤ) := by
          rw [hAn]
          push_cast
          ring
        have hA3_int : (P8747884003002182640.a (n - 3) : ℤ) = (P8747884003002182640.a (n - 4) : ℤ) + (P8747884003002182640.f1 (n - 3) : ℤ) := by
          rw [hA3]
          push_cast
          ring
        have hFn_int : (P8747884003002182640.f1 n : ℤ) = (P8747884003002182640.f1 (n - 3) : ℤ) := by
          rw [hFn]
        linarith [h1, h3, h4, hAn_int, hA3_int, hFn_int, hBn]
  intro n
  simpa [A047347] using key n
