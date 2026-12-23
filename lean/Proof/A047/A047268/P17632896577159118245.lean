import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(2*n, (n+2)²%3)` -/
theorem A047268.P17632896577159118245.correct : A047268.P17632896577159118245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlor1 : ∀ k : ℕ, Nat.lor (2 * k) 1 = 2 * k + 1 := by
      intro k
      apply Nat.eq_of_testBit_eq
      intro i
      change ((2 * k : ℕ) ||| (1 : ℕ)).testBit i = (2 * k + 1).testBit i
      rw [Nat.testBit_lor]
      cases i with
      | zero =>
        simp [Nat.testBit_zero]
      | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
    have hlor0 : ∀ k : ℕ, Nat.lor (2 * k) 0 = 2 * k := by
      intro k
      simp
    have hmod : ∀ k : ℕ, (k + 2) ^ 2 % 3 = if k % 3 = 1 then 0 else 1 := by
      intro k
      have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
        have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
        omega
      rcases h3 with h | h | h
      · rw [if_neg (by omega)]
        have hk' : k = 3 * (k / 3) := by omega
        rw [hk']
        have hexp : (3 * (k / 3) + 2) ^ 2 = 3 * (3 * (k / 3) ^ 2 + 4 * (k / 3) + 1) + 1 := by ring
        rw [hexp]
        omega
      · rw [if_pos h]
        have hk' : k = 3 * (k / 3) + 1 := by omega
        rw [hk']
        have hexp : (3 * (k / 3) + 1 + 2) ^ 2 = 3 * (3 * (k / 3) ^ 2 + 6 * (k / 3) + 3) := by ring
        rw [hexp]
        omega
      · rw [if_neg (by omega)]
        have hk' : k = 3 * (k / 3) + 2 := by omega
        rw [hk']
        have hexp : (3 * (k / 3) + 2 + 2) ^ 2 = 3 * (3 * (k / 3) ^ 2 + 8 * (k / 3) + 5) + 1 := by ring
        rw [hexp]
        omega
    have hbf : ∀ k : ℕ, P17632896577159118245.a k = if k % 3 = 1 then 2 * k else 2 * k + 1 := by
      intro k
      simp only [P17632896577159118245.a, SequenceMachineLib.memo_apply]
      rw [hmod k]
      by_cases hk : k % 3 = 1
      · rw [if_pos hk, if_pos hk, hlor0 k]
      · rw [if_neg hk, if_neg hk, hlor1 k]
    have hR : ∀ k : ℕ, A047268 (k + 1) = P1846918975062122750.a k := by
      intro k
      simp [A047268]
    have hs0 : P1846918975062122750.a 0 = 1 := by
      have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
      simpa [P1846918975062122750.a] using h
    have hs1 : P1846918975062122750.a 1 = 2 := by
      have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
      simpa [P1846918975062122750.a] using h
    have hs2 : P1846918975062122750.a 2 = 5 := by
      have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
      simpa [P1846918975062122750.a] using h
    have hs3 : P1846918975062122750.a 3 = 7 := by
      have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
      simpa [P1846918975062122750.a] using h
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [hbf, hs0, hs1, hs2, hs3, hR]
    · have ih' : ∀ m, m < n → (P17632896577159118245.a m : ℤ) = P1846918975062122750.a m := by
        intro m hm
        rw [ih m hm, hR m]
      have hstep : P1846918975062122750.a n = P1846918975062122750.a (n - 1) + P1846918975062122750.a (n - 3) - P1846918975062122750.a (n - 4) := by
        have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simp; omega)
        have e1 : n - 1 < n := by omega
        have e3 : n - 3 < n := by omega
        have e4 : n - 4 < n := by omega
        simp [e1, e3, e4] at h
        simpa [P1846918975062122750.a] using h
      rw [hR n, hstep, ← ih' (n - 1) (by omega), ← ih' (n - 3) (by omega), ← ih' (n - 4) (by omega), hbf n, hbf (n - 1), hbf (n - 3), hbf (n - 4)]
      have hcase : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
        omega
      rcases hcase with hc | hc | hc
      · rw [if_neg (show ¬ n % 3 = 1 by omega), if_neg (show ¬ (n - 1) % 3 = 1 by omega), if_neg (show ¬ (n - 3) % 3 = 1 by omega), if_neg (show ¬ (n - 4) % 3 = 1 by omega)]
        push_cast
        omega
      · rw [if_pos (show n % 3 = 1 from hc), if_neg (show ¬ (n - 1) % 3 = 1 by omega), if_pos (show (n - 3) % 3 = 1 by omega), if_neg (show ¬ (n - 4) % 3 = 1 by omega)]
        push_cast
        omega
      · rw [if_neg (show ¬ n % 3 = 1 by omega), if_pos (show (n - 1) % 3 = 1 by omega), if_neg (show ¬ (n - 3) % 3 = 1 by omega), if_pos (show (n - 4) % 3 = 1 by omega)]
        push_cast
        omega
