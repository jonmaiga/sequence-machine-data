import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr((2*n)^3)%6]` -/
theorem A047244.P5007088285928329497.correct : A047244.P5007088285928329497.Spec := by
  unfold P5007088285928329497.Spec
  have hf : ∀ j : ℕ, P5007088285928329497.f1 j =
      if j = 0 then 0 else if j % 3 = 1 then 2 else if j % 3 = 2 then 1 else 3 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp [P5007088285928329497.f1, SequenceMachineLib.digitalRoot]
    · have hne : (2 * (j : ℤ)) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (mul_ne_zero (by norm_num) (by exact_mod_cast hj0))
      have habs : ((2 * (j : ℤ)) ^ 3).natAbs = (2 * j) ^ 3 := by
        simp [Int.natAbs_pow, Int.natAbs_mul]
      have hdr : SequenceMachineLib.digitalRoot ((2 * (j : ℤ)) ^ 3) =
          1 + ((2 * j) ^ 3 - 1) % 9 := by
        unfold SequenceMachineLib.digitalRoot
        rw [if_neg hne, habs]
      have h1 : (2 * j) % 9 = (2 * (j % 9)) % 9 := by
        calc (2 * j) % 9 = ((2 % 9) * (j % 9)) % 9 := Nat.mul_mod _ _ _
          _ = ((2 % 9) * ((j % 9) % 9)) % 9 := by rw [Nat.mod_mod]
          _ = (2 * (j % 9)) % 9 := (Nat.mul_mod _ _ _).symm
      have hmod : (2 * j) ^ 3 % 9 = (2 * (j % 9)) ^ 3 % 9 := by
        calc (2 * j) ^ 3 % 9 = ((2 * j) % 9) ^ 3 % 9 := Nat.pow_mod _ _ _
          _ = ((2 * (j % 9)) % 9) ^ 3 % 9 := by rw [h1]
          _ = (2 * (j % 9)) ^ 3 % 9 := (Nat.pow_mod _ _ _).symm
      have hpos : 0 < (2 * j) ^ 3 := pow_pos (by omega) 3
      have hmain : P5007088285928329497.f1 j = (1 + ((2 * j) ^ 3 - 1) % 9) % 6 := by
        unfold P5007088285928329497.f1
        simp only [SequenceMachineLib.memo_apply]
        rw [hdr]
      rw [hmain]
      have hr : j % 9 = 0 ∨ j % 9 = 1 ∨ j % 9 = 2 ∨ j % 9 = 3 ∨ j % 9 = 4 ∨
          j % 9 = 5 ∨ j % 9 = 6 ∨ j % 9 = 7 ∨ j % 9 = 8 := by omega
      rcases hr with h | h | h | h | h | h | h | h | h <;>
        rw [h] at hmod <;> norm_num at hmod <;> split_ifs <;> omega
  have fval0 : P5007088285928329497.f1 0 = 0 := by rw [hf 0]; decide
  have fval1 : P5007088285928329497.f1 1 = 2 := by rw [hf 1]; decide
  have fval2 : P5007088285928329497.f1 2 = 1 := by rw [hf 2]; decide
  have fval3 : P5007088285928329497.f1 3 = 3 := by rw [hf 3]; decide
  have hsucc : ∀ k : ℕ, P5007088285928329497.a (k + 1) =
      P5007088285928329497.a k + P5007088285928329497.f1 (k + 1) := by
    intro k
    unfold P5007088285928329497.a
    simp only [SequenceMachineLib.memo_apply]
    exact Finset.sum_range_succ _ _
  have ha0 : P5007088285928329497.a 0 = 0 := by
    simp [P5007088285928329497.a, fval0]
  have ha1 : P5007088285928329497.a 1 = 2 := by
    simpa [ha0, fval1] using hsucc 0
  have ha2 : P5007088285928329497.a 2 = 3 := by
    simpa [ha1, fval2] using hsucc 1
  have ha3 : P5007088285928329497.a 3 = 6 := by
    simpa [ha2, fval3] using hsucc 2
  have hb0 : P6841592920032044211.a 0 = 0 := by
    unfold P6841592920032044211.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb1 : P6841592920032044211.a 1 = 2 := by
    unfold P6841592920032044211.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb2 : P6841592920032044211.a 2 = 3 := by
    unfold P6841592920032044211.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb3 : P6841592920032044211.a 3 = 6 := by
    unfold P6841592920032044211.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hrecb : ∀ n : ℕ, 4 ≤ n → P6841592920032044211.a n =
      P6841592920032044211.a (n - 1) + P6841592920032044211.a (n - 3) -
        P6841592920032044211.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 3, 6] : List ℤ).length ≤ n := by
      show 4 ≤ n
      exact hn
    unfold P6841592920032044211.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only []
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
      if_pos (show n - 4 < n by omega)]
  have key : ∀ n : ℕ, (P5007088285928329497.a n : ℤ) =
      P6841592920032044211.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [ha0, hb0]; norm_num
        · rw [ha1, hb1]; norm_num
        · rw [ha2, hb2]; norm_num
        · rw [ha3, hb3]; norm_num
      · have hn : 4 ≤ n := by omega
        have hSn_nat : P5007088285928329497.a n =
            P5007088285928329497.a (n - 1) + P5007088285928329497.f1 n := by
          have h := hsucc (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have hS3_nat : P5007088285928329497.a (n - 3) =
            P5007088285928329497.a (n - 4) + P5007088285928329497.f1 (n - 3) := by
          have h := hsucc (n - 4)
          rwa [show n - 4 + 1 = n - 3 by omega] at h
        have hf_eq : P5007088285928329497.f1 n =
            P5007088285928329497.f1 (n - 3) := by
          rw [hf n, hf (n - 3), if_neg (show ¬ n = 0 by omega),
            if_neg (show ¬ n - 3 = 0 by omega), show (n - 3) % 3 = n % 3 by omega]
        have hSn : (P5007088285928329497.a n : ℤ) =
            (P5007088285928329497.a (n - 1) : ℤ) +
              (P5007088285928329497.f1 n : ℤ) := by
          exact_mod_cast hSn_nat
        have hS3 : (P5007088285928329497.a (n - 3) : ℤ) =
            (P5007088285928329497.a (n - 4) : ℤ) +
              (P5007088285928329497.f1 (n - 3) : ℤ) := by
          exact_mod_cast hS3_nat
        have hf_eq_z : (P5007088285928329497.f1 n : ℤ) =
            (P5007088285928329497.f1 (n - 3) : ℤ) := by
          exact_mod_cast hf_eq
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hf3z : (P5007088285928329497.f1 (n - 3) : ℤ) =
            (P5007088285928329497.a (n - 3) : ℤ) -
              (P5007088285928329497.a (n - 4) : ℤ) := by
          linarith [hS3]
        rw [hSn, ih1, hf_eq_z, hf3z, ih3, ih4, hrecb n hn]
        ring
  intro n
  rw [key n]
  simp [A047244]
