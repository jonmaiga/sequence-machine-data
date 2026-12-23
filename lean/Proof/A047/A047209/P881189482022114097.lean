import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(2, and(1, n))]+n` -/
theorem A047209.P881189482022114097.correct : A047209.P881189482022114097.Spec := by
  intro n
  have htest : ∀ i : ℕ, Nat.testBit 1 i = decide (i < 1) := by
    intro i
    by_cases hi : i < 1
    · interval_cases i <;> decide
    · have e : (1 : ℕ) % 2 ^ 1 = 1 := by norm_num
      rw [← e, Nat.testBit_mod_two_pow]
      simp [hi]
  have hland : ∀ m : ℕ, Nat.land 1 m = m % 2 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 &&& m).testBit i) = (m % 2).testBit i
    rw [Nat.testBit_land, htest i]
    have e : (2 : ℕ) = 2 ^ 1 := by norm_num
    rw [e, Nat.testBit_mod_two_pow]
  have hf : ∀ j : ℕ, A047209.P881189482022114097.f1 j = (j % 2) + 1 := by
    intro j
    simp only [A047209.P881189482022114097.f1, SequenceMachineLib.memo_apply]
    rw [hland j]
    have hjlt : j % 2 < 2 := Nat.mod_lt j (by norm_num)
    by_cases hj0 : j % 2 = 0
    · simp [hj0]
    · have hj1 : j % 2 = 1 := by omega
      simp [hj1]
  have hf3 : ∀ k : ℕ, A047209.P881189482022114097.f1 k +
      A047209.P881189482022114097.f1 (k + 1) = 3 := by
    intro k
    rw [hf k, hf (k + 1)]
    by_cases hk0 : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      omega
    · have hk1 : k % 2 = 1 := by omega
      have hk2 : (k + 1) % 2 = 0 := by omega
      omega
  have hb0 : A047209.P980479515713272986.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := 0) (by decide)
    show SequenceMachineLib.rec [1, 4] (fun n a => a (n - 2) + 5) 0 = 1
    simpa using h
  have hb1 : A047209.P980479515713272986.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := 1) (by decide)
    show SequenceMachineLib.rec [1, 4] (fun n a => a (n - 2) + 5) 1 = 4
    simpa using h
  have hb_rec : ∀ n : ℕ, 2 ≤ n →
      A047209.P980479515713272986.a n =
        A047209.P980479515713272986.a (n - 2) + 5 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 4] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := n) (by simpa using hn)
    show SequenceMachineLib.rec [1, 4] (fun n a => a (n - 2) + 5) n =
      SequenceMachineLib.rec [1, 4] (fun n a => a (n - 2) + 5) (n - 2) + 5
    rw [h]
    simp [show n - 2 < n by omega]
  have ha0 : A047209.P881189482022114097.a 0 = 1 := by
    simp [A047209.P881189482022114097.a, hf 0]
  have ha1 : A047209.P881189482022114097.a 1 = 4 := by
    simp [A047209.P881189482022114097.a, Finset.sum_range_succ, hf 0, hf 1]
  have ha2 : ∀ m : ℕ, A047209.P881189482022114097.a (m + 2) =
      A047209.P881189482022114097.a m + 5 := by
    intro m
    have hpair : A047209.P881189482022114097.f1 (m + 1) +
        A047209.P881189482022114097.f1 (m + 2) = 3 := by
      have h := hf3 (m + 1)
      have e : m + 1 + 1 = m + 2 := by ring
      rw [e] at h
      exact h
    simp only [A047209.P881189482022114097.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    omega
  have ha_rec : ∀ n : ℕ, 2 ≤ n →
      A047209.P881189482022114097.a n =
        A047209.P881189482022114097.a (n - 2) + 5 := by
    intro n hn
    have h := ha2 (n - 2)
    have e : n - 2 + 2 = n := by omega
    rw [e] at h
    exact h
  have main : ∀ n : ℕ, A047209.P881189482022114097.a n =
      A047209.P980479515713272986.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn2 : 2 ≤ n
      · rw [ha_rec n hn2, hb_rec n hn2, ih (n - 2) (by omega)]
      · have hnlt : n < 2 := by omega
        interval_cases n
        · rw [ha0, hb0]
        · rw [ha1, hb1]
  show (A047209.P881189482022114097.a n : ℤ) =
    (A047209.P980479515713272986.a n : ℤ)
  rw [main n]
