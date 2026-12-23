import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(2, (n+1)^3)]+n` -/
theorem A047260.P9747632776081068086.correct : A047260.P9747632776081068086.Spec := by
  have hf : ∀ j, A047260.P9747632776081068086.f1 j = if j % 4 = 2 then 2 else 0 := by
    intro j
    have hland : ∀ x : ℕ, Nat.land 2 x = x % 4 - x % 2 := by
      intro x
      apply Nat.eq_of_testBit_eq
      intro i
      change (2 &&& x).testBit i = (x % 4 - x % 2).testBit i
      rw [Nat.testBit_land]
      by_cases hi : i < 2
      · interval_cases i
        · have h2t : Nat.testBit 2 0 = false := by decide
          have hmod : (x % 4 - x % 2) % 2 = 0 := by omega
          simp [Nat.testBit, Nat.bodd, h2t, hmod]
        · have h2t : Nat.testBit 2 1 = true := by decide
          have hrdiv2 : ((x % 4 - x % 2) / 2) % 2 = (x / 2) % 2 := by omega
          simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, h2t, hrdiv2]
      · have hi2 : 2 ≤ i := by omega
        have hpow : 4 ≤ 2 ^ i := by
          calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi2
        have h2div : 2 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        have hrlt : x % 4 - x % 2 < 2 ^ i := by
          have hlt := Nat.mod_lt x (show 0 < 4 by norm_num)
          omega
        have hrdiv : (x % 4 - x % 2) / 2 ^ i = 0 := Nat.div_eq_of_lt hrlt
        have h2t : Nat.testBit 2 i = false := by
          simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, h2div]
        have hrt : Nat.testBit (x % 4 - x % 2) i = false := by
          simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hrdiv]
        simp [h2t, hrt]
    have h4 : ((j + 1) ^ 3) % 4 = (((j + 1) % 4) ^ 3) % 4 := by
      rw [Nat.pow_mod]
    have h2 : ((j + 1) ^ 3) % 2 = (((j + 1) % 2) ^ 3) % 2 := by
      rw [Nat.pow_mod]
    have hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by
      have hlt := Nat.mod_lt j (show 0 < 4 by norm_num)
      omega
    have e4 : (j + 1) % 4 = (j % 4 + 1) % 4 := by omega
    have e2 : (j + 1) % 2 = (j % 4 + 1) % 2 := by omega
    simp only [A047260.P9747632776081068086.f1, SequenceMachineLib.memo_apply]
    rw [hland, h4, h2]
    rcases hj with h | h | h | h <;> rw [e4, e2, h] <;> norm_num
  have key : ∀ n, (A047260.P9747632776081068086.a n : ℤ) =
      (A047260.P13222535487743843889.a n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;>
          simp [A047260.P9747632776081068086.a, A047260.P13222535487743843889.a, hf,
            Finset.sum_range_succ, SequenceMachineLib.rec_of_lt]
      · have hn4 : 4 ≤ n := by omega
        have hB : A047260.P13222535487743843889.a n =
            A047260.P13222535487743843889.a (n - 4) + 6 := by
          have h := SequenceMachineLib.rec_of_le [0, 1, 4, 5] (fun n a => a (n - 4) + 6)
            (n := n) (by simp; omega)
          simp only [A047260.P13222535487743843889.a, SequenceMachineLib.memo_apply]
          rw [h]
          simp [show n - 4 < n by omega]
        have hmid : A047260.P9747632776081068086.f1 (n - 3) +
            A047260.P9747632776081068086.f1 (n - 2) +
            A047260.P9747632776081068086.f1 (n - 1) +
            A047260.P9747632776081068086.f1 n = 2 := by
          have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
            have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
            omega
          have e1 : (n - 3) % 4 = (n % 4 + 1) % 4 := by omega
          have e2 : (n - 2) % 4 = (n % 4 + 2) % 4 := by omega
          have e3 : (n - 1) % 4 = (n % 4 + 3) % 4 := by omega
          simp only [hf]
          rcases hcases with h | h | h | h <;> rw [e1, e2, e3, h] <;> norm_num
        have hsum : ∑ j ∈ Finset.range (n + 1), A047260.P9747632776081068086.f1 j =
            ∑ j ∈ Finset.range (n - 3), A047260.P9747632776081068086.f1 j + 2 := by
          rw [show n + 1 = (n - 3) + 4 by omega, Finset.sum_range_add]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
          rw [show n - 3 + 1 = n - 2 by omega, show n - 3 + 2 = n - 1 by omega,
            show n - 3 + 3 = n by omega]
          omega
        have ha : A047260.P9747632776081068086.a n =
            A047260.P9747632776081068086.a (n - 4) + 6 := by
          simp only [A047260.P9747632776081068086.a, SequenceMachineLib.memo_apply]
          rw [show n - 4 + 1 = n - 3 by omega, hsum]
          omega
        rw [ha, hB]
        have hih := ih (n - 4) (by omega)
        push_cast
        rw [hih]
  intro n
  have hn := key n
  simpa [A047260] using hn
