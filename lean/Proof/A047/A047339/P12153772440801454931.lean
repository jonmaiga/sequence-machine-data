import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2*gcd(3, n)-1]-3` -/
theorem A047339.P12153772440801454931.correct : A047339.P12153772440801454931.Spec := by
  have hf : ∀ j : ℕ, P12153772440801454931.f1 j = if 3 ∣ j then (5 : ℤ) else 1 := by
    intro j
    have hcases : Nat.gcd 3 j = 1 ∨ Nat.gcd 3 j = 3 := by
      have hmem : Nat.gcd 3 j ∈ Nat.divisors 3 := by
        rw [Nat.mem_divisors]
        exact ⟨Nat.gcd_dvd_left 3 j, by norm_num⟩
      have hdivs : Nat.divisors 3 = {1, 3} := by decide
      rw [hdivs] at hmem
      simpa using hmem
    simp only [P12153772440801454931.f1, SequenceMachineLib.memo_apply]
    by_cases hj : 3 ∣ j
    · rw [if_pos hj]
      have hg : Nat.gcd 3 j = 3 := by
        rcases hcases with h | h
        · exfalso
          have hdvd : 3 ∣ Nat.gcd 3 j := Nat.dvd_gcd dvd_rfl hj
          rw [h] at hdvd
          norm_num at hdvd
        · exact h
      rw [hg]
      norm_num
    · rw [if_neg hj]
      have hg : Nat.gcd 3 j = 1 := by
        rcases hcases with h | h
        · exact h
        · exfalso
          apply hj
          have hdvd := Nat.gcd_dvd_right 3 j
          rw [h] at hdvd
          exact hdvd
      rw [hg]
      norm_num
  have hstep : ∀ k : ℕ, P12153772440801454931.a (k + 1) =
      P12153772440801454931.a k + P12153772440801454931.f1 (k + 1) := by
    intro k
    simp only [P12153772440801454931.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have hA : ∀ n : ℕ, P12153772440801454931.a n =
      (n : ℤ) + 4 * ((n / 3 : ℕ) : ℤ) + 2 := by
    intro n
    induction n with
    | zero =>
      have ha0 : P12153772440801454931.a 0 = 2 := by
        simp [P12153772440801454931.a, hf 0]
      rw [ha0]
      norm_num
    | succ k ih =>
      rw [hstep k, ih, hf (k + 1)]
      by_cases h3 : 3 ∣ k + 1
      · rw [if_pos h3]
        rcases h3 with ⟨t, ht⟩
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        rw [hdiv]
        push_cast
        ring
      · rw [if_neg h3]
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [hdiv]
        push_cast
        ring
  have hb0 : P14315633760646662671.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hb1 : P14315633760646662671.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hb2 : P14315633760646662671.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hb3 : P14315633760646662671.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P14315633760646662671.a] using h
  have hrec : ∀ n : ℕ, 4 ≤ n → P14315633760646662671.a n =
      P14315633760646662671.a (n - 1) + P14315633760646662671.a (n - 3) -
        P14315633760646662671.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [P14315633760646662671.a, h1, h3, h4] using h
  have hB : ∀ n : ℕ, P14315633760646662671.a n =
      (n : ℤ) + 4 * ((n / 3 : ℕ) : ℤ) + 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hb0]; norm_num
        · rw [hb1]; norm_num
        · rw [hb2]; norm_num
        · rw [hb3]; norm_num
      · push_neg at hn
        rw [hrec n hn, ih (n - 1) (by omega), ih (n - 3) (by omega),
          ih (n - 4) (by omega)]
        omega
  intro n
  have hR : A047339 (n + 1) = P14315633760646662671.a n := by
    simp [A047339]
  rw [hA n, hR, hB n]
