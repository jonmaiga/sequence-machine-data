import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(7*n, gcd(2, n))/4)` -/
theorem A047372.P48551586672952998.correct : A047372.P48551586672952998.Spec := by
  intro n
  have hgcd : ∀ n : ℕ, Nat.gcd 2 n = if n % 2 = 0 then 2 else 1 := by
    intro n
    by_cases hn : n % 2 = 0
    · rw [if_pos hn]
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left 2 n
      · exact Nat.dvd_gcd (dvd_refl 2) ⟨n / 2, by omega⟩
    · rw [if_neg hn]
      have hdvd : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
      have hle : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by norm_num)
      have hne : Nat.gcd 2 n ≠ 2 := by
        intro h
        have hdvd_n : 2 ∣ n := by
          have hd := Nat.gcd_dvd_right 2 n
          rw [h] at hd
          exact hd
        obtain ⟨k, hk⟩ := hdvd_n
        omega
      omega
  have hxor1 : ∀ x : ℕ, Nat.xor x 1 = if x % 2 = 0 then x + 1 else x - 1 := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    show (x ^^^ 1).testBit i = (if x % 2 = 0 then x + 1 else x - 1).testBit i
    rw [Nat.testBit_xor]
    by_cases hx : x % 2 = 0
    · rw [if_pos hx]
      have hd : (x + 1) / 2 = x / 2 := by omega
      cases i with
      | zero =>
          have e1 : Nat.testBit x 0 = false := by simp [Nat.testBit, hx]
          have e2 : Nat.testBit 1 0 = true := by decide
          have e3 : Nat.testBit (x + 1) 0 = true := by
            have h1 : (x + 1) % 2 = 1 := by omega
            simp [Nat.testBit, h1]
          simp [e1, e2, e3]
      | succ j =>
          simp only [Nat.testBit_succ]
          rw [hd]
          have hz : Nat.testBit (1 / 2) j = false := by
            show Nat.testBit 0 j = false
            simp [Nat.testBit]
          simp [hz]
    · rw [if_neg hx]
      have hx1 : x % 2 = 1 := by omega
      have hd : (x - 1) / 2 = x / 2 := by omega
      cases i with
      | zero =>
          have e1 : Nat.testBit x 0 = true := by simp [Nat.testBit, hx1]
          have e2 : Nat.testBit 1 0 = true := by decide
          have e3 : Nat.testBit (x - 1) 0 = false := by
            have h1 : (x - 1) % 2 = 0 := by omega
            simp [Nat.testBit, h1]
          simp [e1, e2, e3]
      | succ j =>
          simp only [Nat.testBit_succ]
          rw [hd]
          have hz : Nat.testBit (1 / 2) j = false := by
            show Nat.testBit 0 j = false
            simp [Nat.testBit]
          simp [hz]
  have hxor2 : ∀ x : ℕ, Nat.xor x 2 = if (x / 2) % 2 = 0 then x + 2 else x - 2 := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    show (x ^^^ 2).testBit i = (if (x / 2) % 2 = 0 then x + 2 else x - 2).testBit i
    rw [Nat.testBit_xor]
    by_cases hx : (x / 2) % 2 = 0
    · rw [if_pos hx]
      cases i with
      | zero =>
          have e2 : Nat.testBit 2 0 = false := by decide
          have e3 : Nat.testBit (x + 2) 0 = Nat.testBit x 0 := by
            have hmod : (x + 2) % 2 = x % 2 := by omega
            simp [Nat.testBit, hmod]
          simp [e2, e3]
      | succ j =>
          cases j with
          | zero =>
              have hd : (x + 2) / 2 = x / 2 + 1 := by omega
              have hmod : (x / 2 + 1) % 2 = 1 := by omega
              have ex0 : Nat.testBit (x / 2) 0 = false := by simp [Nat.testBit, hx]
              have ex1 : Nat.testBit (x / 2 + 1) 0 = true := by simp [Nat.testBit, hmod]
              have e20 : Nat.testBit (2 / 2) 0 = true := by decide
              simp only [Nat.testBit_succ]
              rw [hd]
              simp [ex0, ex1, e20]
          | succ j =>
              have hd : (x + 2) / 2 / 2 = x / 2 / 2 := by omega
              simp only [Nat.testBit_succ]
              rw [hd]
              have hz : Nat.testBit ((2 / 2) / 2) j = false := by
                show Nat.testBit 0 j = false
                simp [Nat.testBit]
              simp [hz]
    · rw [if_neg hx]
      have hx1 : (x / 2) % 2 = 1 := by omega
      cases i with
      | zero =>
          have e2 : Nat.testBit 2 0 = false := by decide
          have e3 : Nat.testBit (x - 2) 0 = Nat.testBit x 0 := by
            have hmod : (x - 2) % 2 = x % 2 := by omega
            simp [Nat.testBit, hmod]
          simp [e2, e3]
      | succ j =>
          cases j with
          | zero =>
              have hd : (x - 2) / 2 = x / 2 - 1 := by omega
              have hmod : (x / 2 - 1) % 2 = 0 := by omega
              have ex0 : Nat.testBit (x / 2) 0 = true := by simp [Nat.testBit, hx1]
              have ex1 : Nat.testBit (x / 2 - 1) 0 = false := by simp [Nat.testBit, hmod]
              have e20 : Nat.testBit (2 / 2) 0 = true := by decide
              simp only [Nat.testBit_succ]
              rw [hd]
              simp [ex0, ex1, e20]
          | succ j =>
              have hd : (x - 2) / 2 / 2 = x / 2 / 2 := by omega
              simp only [Nat.testBit_succ]
              rw [hd]
              have hz : Nat.testBit ((2 / 2) / 2) j = false := by
                show Nat.testBit 0 j = false
                simp [Nat.testBit]
              simp [hz]
  have hfa : ∀ n : ℕ, A047372.P48551586672952998.a n =
      ⌈(Nat.xor (7 * n) (Nat.gcd 2 n) : ℚ) / 4⌉ := by
    intro n
    simp only [A047372.P48551586672952998.a, SequenceMachineLib.memo_apply]
  have hf0 : ∀ k : ℕ, A047372.P48551586672952998.a (4 * k) = 7 * (k : ℤ) + 1 := by
    intro k
    have hx : Nat.xor (7 * (4 * k)) (Nat.gcd 2 (4 * k)) = 28 * k + 2 := by
      rw [hgcd, if_pos (show (4 * k) % 2 = 0 by omega), hxor2,
        if_pos (show ((7 * (4 * k)) / 2) % 2 = 0 by omega)]
      omega
    rw [hfa, hx, Int.ceil_eq_iff]
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
  have hf1 : ∀ k : ℕ, A047372.P48551586672952998.a (4 * k + 1) = 7 * (k : ℤ) + 2 := by
    intro k
    have hx : Nat.xor (7 * (4 * k + 1)) (Nat.gcd 2 (4 * k + 1)) = 28 * k + 6 := by
      rw [hgcd, if_neg (show ¬ (4 * k + 1) % 2 = 0 by omega), hxor1,
        if_neg (show ¬ (7 * (4 * k + 1)) % 2 = 0 by omega)]
      omega
    rw [hfa, hx, Int.ceil_eq_iff]
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
  have hf2 : ∀ k : ℕ, A047372.P48551586672952998.a (4 * k + 2) = 7 * (k : ℤ) + 3 := by
    intro k
    have hx : Nat.xor (7 * (4 * k + 2)) (Nat.gcd 2 (4 * k + 2)) = 28 * k + 12 := by
      rw [hgcd, if_pos (show (4 * k + 2) % 2 = 0 by omega), hxor2,
        if_neg (show ¬ ((7 * (4 * k + 2)) / 2) % 2 = 0 by omega)]
      omega
    rw [hfa, hx, Int.ceil_eq_iff]
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
  have hf3 : ∀ k : ℕ, A047372.P48551586672952998.a (4 * k + 3) = 7 * (k : ℤ) + 5 := by
    intro k
    have hx : Nat.xor (7 * (4 * k + 3)) (Nat.gcd 2 (4 * k + 3)) = 28 * k + 20 := by
      rw [hgcd, if_neg (show ¬ (4 * k + 3) % 2 = 0 by omega), hxor1,
        if_neg (show ¬ (7 * (4 * k + 3)) % 2 = 0 by omega)]
      omega
    rw [hfa, hx, Int.ceil_eq_iff]
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
  have hb0 : A047372.P3641374813680755785.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb1 : A047372.P3641374813680755785.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb2 : A047372.P3641374813680755785.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb3 : A047372.P3641374813680755785.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hb4 : A047372.P3641374813680755785.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [A047372.P3641374813680755785.a] using h
  have hbrec : ∀ m : ℕ, 5 ≤ m →
      A047372.P3641374813680755785.a m =
        A047372.P3641374813680755785.a (m - 1) +
          A047372.P3641374813680755785.a (m - 4) -
          A047372.P3641374813680755785.a (m - 5) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 3, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) (by simpa using hm)
    have hlt1 : m - 1 < m := by omega
    have hlt4 : m - 4 < m := by omega
    have hlt5 : m - 5 < m := by omega
    simp only [A047372.P3641374813680755785.a]
    rw [h]
    dsimp only
    rw [if_pos hlt1, if_pos hlt4, if_pos hlt5]
  have key : ∀ m : ℕ, A047372.P3641374813680755785.a m =
      A047372.P48551586672952998.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        by_cases hm : m < 5
        · have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · rw [hb0]
            have h := hf0 0
            simpa using h.symm
          · rw [hb1]
            have h := hf1 0
            simpa using h.symm
          · rw [hb2]
            have h := hf2 0
            simpa using h.symm
          · rw [hb3]
            have h := hf3 0
            simpa using h.symm
          · rw [hb4]
            have h := hf0 1
            simpa using h.symm
        · have hm5 : 5 ≤ m := by omega
          have hrec := hbrec m hm5
          have ih1 := ih (m - 1) (by omega)
          have ih4 := ih (m - 4) (by omega)
          have ih5 := ih (m - 5) (by omega)
          rw [hrec, ih1, ih4, ih5]
          have hrlt : m % 4 < 4 := by omega
          have hm_eq : m = 4 * (m / 4) + m % 4 := by omega
          by_cases hr0 : m % 4 = 0
          · have hk : 2 ≤ m / 4 := by omega
            have e_m : m = 4 * (m / 4) := by omega
            have e1 : m - 1 = 4 * ((m / 4) - 1) + 3 := by omega
            have e4 : m - 4 = 4 * ((m / 4) - 1) := by omega
            have e5 : m - 5 = 4 * ((m / 4) - 2) + 3 := by omega
            have hfm : A047372.P48551586672952998.a m =
                7 * ((m / 4 : ℕ) : ℤ) + 1 := by
              have h := hf0 (m / 4)
              rw [← e_m] at h
              exact h
            have hf1m : A047372.P48551586672952998.a (m - 1) =
                7 * (((m / 4 - 1 : ℕ)) : ℤ) + 5 := by
              have h := hf3 ((m / 4) - 1)
              rw [← e1] at h
              exact h
            have hf4m : A047372.P48551586672952998.a (m - 4) =
                7 * (((m / 4 - 1 : ℕ)) : ℤ) + 1 := by
              have h := hf0 ((m / 4) - 1)
              rw [← e4] at h
              exact h
            have hf5m : A047372.P48551586672952998.a (m - 5) =
                7 * (((m / 4 - 2 : ℕ)) : ℤ) + 5 := by
              have h := hf3 ((m / 4) - 2)
              rw [← e5] at h
              exact h
            rw [hfm, hf1m, hf4m, hf5m]
            have c1 : (((m / 4 - 1 : ℕ)) : ℤ) = ((m / 4 : ℕ) : ℤ) - 1 := by omega
            have c2 : (((m / 4 - 2 : ℕ)) : ℤ) = ((m / 4 : ℕ) : ℤ) - 2 := by omega
            rw [c1, c2]
            ring
          · by_cases hr1 : m % 4 = 1
            · have hk : 1 ≤ m / 4 := by omega
              have e_m : m = 4 * (m / 4) + 1 := by omega
              have e1 : m - 1 = 4 * (m / 4) := by omega
              have e4 : m - 4 = 4 * ((m / 4) - 1) + 1 := by omega
              have e5 : m - 5 = 4 * ((m / 4) - 1) := by omega
              have hfm : A047372.P48551586672952998.a m =
                  7 * ((m / 4 : ℕ) : ℤ) + 2 := by
                have h := hf1 (m / 4)
                rw [← e_m] at h
                exact h
              have hf1m : A047372.P48551586672952998.a (m - 1) =
                  7 * ((m / 4 : ℕ) : ℤ) + 1 := by
                have h := hf0 (m / 4)
                rw [← e1] at h
                exact h
              have hf4m : A047372.P48551586672952998.a (m - 4) =
                  7 * (((m / 4 - 1 : ℕ)) : ℤ) + 2 := by
                have h := hf1 ((m / 4) - 1)
                rw [← e4] at h
                exact h
              have hf5m : A047372.P48551586672952998.a (m - 5) =
                  7 * (((m / 4 - 1 : ℕ)) : ℤ) + 1 := by
                have h := hf0 ((m / 4) - 1)
                rw [← e5] at h
                exact h
              rw [hfm, hf1m, hf4m, hf5m]
              have c1 : (((m / 4 - 1 : ℕ)) : ℤ) = ((m / 4 : ℕ) : ℤ) - 1 := by omega
              rw [c1]
              ring
            · by_cases hr2 : m % 4 = 2
              · have hk : 1 ≤ m / 4 := by omega
                have e_m : m = 4 * (m / 4) + 2 := by omega
                have e1 : m - 1 = 4 * (m / 4) + 1 := by omega
                have e4 : m - 4 = 4 * ((m / 4) - 1) + 2 := by omega
                have e5 : m - 5 = 4 * ((m / 4) - 1) + 1 := by omega
                have hfm : A047372.P48551586672952998.a m =
                    7 * ((m / 4 : ℕ) : ℤ) + 3 := by
                  have h := hf2 (m / 4)
                  rw [← e_m] at h
                  exact h
                have hf1m : A047372.P48551586672952998.a (m - 1) =
                    7 * ((m / 4 : ℕ) : ℤ) + 2 := by
                  have h := hf1 (m / 4)
                  rw [← e1] at h
                  exact h
                have hf4m : A047372.P48551586672952998.a (m - 4) =
                    7 * (((m / 4 - 1 : ℕ)) : ℤ) + 3 := by
                  have h := hf2 ((m / 4) - 1)
                  rw [← e4] at h
                  exact h
                have hf5m : A047372.P48551586672952998.a (m - 5) =
                    7 * (((m / 4 - 1 : ℕ)) : ℤ) + 2 := by
                  have h := hf1 ((m / 4) - 1)
                  rw [← e5] at h
                  exact h
                rw [hfm, hf1m, hf4m, hf5m]
                have c1 : (((m / 4 - 1 : ℕ)) : ℤ) = ((m / 4 : ℕ) : ℤ) - 1 := by omega
                rw [c1]
                ring
              · have hr3 : m % 4 = 3 := by omega
                have hk : 1 ≤ m / 4 := by omega
                have e_m : m = 4 * (m / 4) + 3 := by omega
                have e1 : m - 1 = 4 * (m / 4) + 2 := by omega
                have e4 : m - 4 = 4 * ((m / 4) - 1) + 3 := by omega
                have e5 : m - 5 = 4 * ((m / 4) - 1) + 2 := by omega
                have hfm : A047372.P48551586672952998.a m =
                    7 * ((m / 4 : ℕ) : ℤ) + 5 := by
                  have h := hf3 (m / 4)
                  rw [← e_m] at h
                  exact h
                have hf1m : A047372.P48551586672952998.a (m - 1) =
                    7 * ((m / 4 : ℕ) : ℤ) + 3 := by
                  have h := hf2 (m / 4)
                  rw [← e1] at h
                  exact h
                have hf4m : A047372.P48551586672952998.a (m - 4) =
                    7 * (((m / 4 - 1 : ℕ)) : ℤ) + 5 := by
                  have h := hf3 ((m / 4) - 1)
                  rw [← e4] at h
                  exact h
                have hf5m : A047372.P48551586672952998.a (m - 5) =
                    7 * (((m / 4 - 1 : ℕ)) : ℤ) + 3 := by
                  have h := hf2 ((m / 4) - 1)
                  rw [← e5] at h
                  exact h
                rw [hfm, hf1m, hf4m, hf5m]
                have c1 : (((m / 4 - 1 : ℕ)) : ℤ) = ((m / 4 : ℕ) : ℤ) - 1 := by omega
                rw [c1]
                ring
  have hk := key n
  simp only [A047372, Nat.add_sub_cancel]
  exact hk.symm
