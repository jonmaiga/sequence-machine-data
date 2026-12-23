import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n+1-ceil(xor(2, n)/4)` -/
theorem A047324.P9354683026474536348.correct : A047324.P9354683026474536348.Spec := by
  intro n
  have htb : ∀ m i : ℕ, Nat.testBit (m / 4) i = Nat.testBit m (i + 2) := by
    intro m i
    show Nat.testBit (m / 4) i = Nat.testBit m (Nat.succ (Nat.succ i))
    rw [Nat.testBit_succ, Nat.testBit_succ]
    simp [Nat.div_div_eq_div_mul]
  have htb2 : ∀ i : ℕ, Nat.testBit 2 (i + 2) = false := by
    intro i
    show Nat.testBit 2 (Nat.succ (Nat.succ i)) = false
    rw [Nat.testBit_succ, Nat.testBit_succ]
    simp
  have hxor_div : ∀ k : ℕ, (Nat.xor 2 k) / 4 = k / 4 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [htb (Nat.xor 2 k) i, htb k i]
    show Nat.testBit (2 ^^^ k) (i + 2) = Nat.testBit k (i + 2)
    rw [Nat.testBit_xor, htb2 i]
    simp only [Bool.false_xor]
  have hadd0_4 : ∀ m : ℕ, Nat.testBit (m + 4) 0 = Nat.testBit m 0 := by
    intro m
    simp [Nat.add_mod] <;> omega
  have hadd0_2 : ∀ m : ℕ, Nat.testBit (m + 2) 0 = Nat.testBit m 0 := by
    intro m
    simp [Nat.add_mod] <;> omega
  have hadd1_4 : ∀ m : ℕ, Nat.testBit (m + 4) 1 = Nat.testBit m 1 := by
    intro m
    show Nat.testBit (m + 4) (Nat.succ 0) = Nat.testBit m (Nat.succ 0)
    rw [Nat.testBit_succ, Nat.testBit_succ, show (m + 4) / 2 = m / 2 + 2 by omega]
    exact hadd0_2 (m / 2)
  have h2_0 : Nat.testBit 2 0 = false := by decide
  have h2_1 : Nat.testBit 2 1 = true := by decide
  have hxor_add : ∀ k : ℕ, Nat.xor 2 (k + 4) = Nat.xor 2 k + 4 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 2
    · interval_cases i
      · show Nat.testBit (2 ^^^ (k + 4)) 0 = Nat.testBit ((2 ^^^ k) + 4) 0
        simp only [Nat.testBit_xor, hadd0_4, h2_0]
      · show Nat.testBit (2 ^^^ (k + 4)) 1 = Nat.testBit ((2 ^^^ k) + 4) 1
        simp only [Nat.testBit_xor, hadd1_4, h2_1]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 2 := ⟨i - 2, by omega⟩
      have e1 : (k + 4) / 4 = k / 4 + 1 := by omega
      have e2 : (Nat.xor 2 k + 4) / 4 = (Nat.xor 2 k) / 4 + 1 := by omega
      show Nat.testBit (2 ^^^ (k + 4)) (j + 2) = Nat.testBit (Nat.xor 2 k + 4) (j + 2)
      rw [Nat.testBit_xor, htb2 j]
      simp only [Bool.false_xor]
      rw [← htb (k + 4) j, ← htb (Nat.xor 2 k + 4) j, e1, e2, hxor_div k]
  have hshift : ∀ k : ℕ, P9354683026474536348.a (k + 4) = P9354683026474536348.a k + 7 := by
    intro k
    simp only [P9354683026474536348.a, SequenceMachineLib.memo_apply]
    rw [hxor_add k]
    have hceil : (((Nat.xor 2 k + 4 : ℕ) : ℚ) / 4) = ((Nat.xor 2 k : ℚ) / 4) + 1 := by
      push_cast
      ring
    rw [hceil, Int.ceil_add_one]
    push_cast
    ring
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 5
  · interval_cases n <;> norm_num [P9354683026474536348.a, A047324, A047324.P9945342899433440755.a, SequenceMachineLib.rec_of_lt, SequenceMachineLib.memo_apply]
  · have h5 : 5 ≤ n := by omega
    have hrecn : A047324.P9945342899433440755.a n =
        A047324.P9945342899433440755.a (n - 1) + A047324.P9945342899433440755.a (n - 4) -
          A047324.P9945342899433440755.a (n - 5) := by
      have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 5, 6, 7]
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using h5)
      simp only [A047324.P9945342899433440755.a]
      rw [h]
      simp only []
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have e1 : A047324.P9945342899433440755.a (n - 1) = P9354683026474536348.a (n - 1) := by
      rw [ih (n - 1) (by omega)]
      simp only [A047324]
      rw [show n - 1 + 1 - 1 = n - 1 by omega]
    have e4 : A047324.P9945342899433440755.a (n - 4) = P9354683026474536348.a (n - 4) := by
      rw [ih (n - 4) (by omega)]
      simp only [A047324]
      rw [show n - 4 + 1 - 1 = n - 4 by omega]
    have e5 : A047324.P9945342899433440755.a (n - 5) = P9354683026474536348.a (n - 5) := by
      rw [ih (n - 5) (by omega)]
      simp only [A047324]
      rw [show n - 5 + 1 - 1 = n - 5 by omega]
    have hs1 : P9354683026474536348.a n = P9354683026474536348.a (n - 4) + 7 := by
      have h := hshift (n - 4)
      rwa [show n - 4 + 4 = n by omega] at h
    have hs2 : P9354683026474536348.a (n - 1) = P9354683026474536348.a (n - 5) + 7 := by
      have h := hshift (n - 5)
      rwa [show n - 5 + 4 = n - 1 by omega] at h
    have hA : A047324 (n + 1) = A047324.P9945342899433440755.a n := by
      simp only [A047324]
      rw [show n + 1 - 1 = n by omega]
    rw [hA, hrecn, e1, e4, e5]
    linarith
