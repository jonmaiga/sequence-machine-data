import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(3*(n+1)-3, 1)` -/
theorem A047241.P10001175269920316629.correct : A047241.P10001175269920316629.Spec := by
  have hlor_nat : ∀ m : ℕ, (m ||| 1) = if m % 2 = 0 then m + 1 else m := by
    intro m
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        have hm1 : (m + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.testBit_lor, hm, hm1]
      | succ i =>
        have hd1 : (m + 1) / 2 = m / 2 := by omega
        have hone : (1 : ℕ).testBit (i + 1) = false := by
          simp [Nat.testBit_succ]
        rw [Nat.testBit_lor, hone]
        simp only [Bool.or_false]
        rw [Nat.testBit_succ, Nat.testBit_succ, hd1]
    · rw [if_neg hm]
      have hm1 : m % 2 = 1 := by
        have hlt := Nat.mod_lt m (show 0 < 2 by norm_num)
        omega
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp [Nat.testBit_zero, Nat.testBit_lor, hm1]
      | succ i =>
        have hone : (1 : ℕ).testBit (i + 1) = false := by
          simp [Nat.testBit_succ]
        rw [Nat.testBit_lor, hone]
        simp only [Bool.or_false]
  have hlorInt : ∀ m : ℕ, Int.lor (m : ℤ) 1 =
      if m % 2 = 0 then (m : ℤ) + 1 else (m : ℤ) := by
    intro m
    have hcast : Int.lor (m : ℤ) 1 = (((m ||| 1 : ℕ)) : ℤ) := by
      have e1 : (m : ℤ) = Int.ofNat m := rfl
      have e2 : (1 : ℤ) = Int.ofNat 1 := rfl
      rw [e1, e2]
      show Int.ofNat (m ||| 1) = Int.ofNat (m ||| 1)
      rfl
    rw [hcast, hlor_nat m]
    by_cases hm : m % 2 = 0
    · simp [hm]
    · simp [hm]
  have hb : ∀ n : ℕ, A047241.P5476610723129142598.a n =
      if n % 2 = 0 then 3 * (n : ℤ) + 1 else 3 * (n : ℤ) := by
    intro n
    induction n with
    | zero =>
      have hlt : 0 < ([1] : List ℤ).length := by simp
      simp only [A047241.P5476610723129142598.a]
      rw [SequenceMachineLib.rec_of_lt _ _ hlt]
      simp
    | succ n ih =>
      have hle : ([1] : List ℤ).length ≤ n + 1 := by simp
      have hrec : A047241.P5476610723129142598.a (n + 1) =
          6 * (((n + 1 : ℕ) : ℤ) + 1) -
            A047241.P5476610723129142598.a n - 8 := by
        simp only [A047241.P5476610723129142598.a]
        rw [SequenceMachineLib.rec_of_le _ _ hle] <;> simp <;> push_cast <;> ring
      rw [hrec, ih]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by
        have hlt := Nat.mod_lt n (show 0 < 2 by norm_num)
        omega
      rcases hmod with hn | hn
      · have hn1 : (n + 1) % 2 = 1 := by omega
        have hn1ne : ¬ (n + 1) % 2 = 0 := by omega
        rw [if_pos hn, if_neg hn1ne]; push_cast; ring
      · have hnne : ¬ n % 2 = 0 := by omega
        have hn1 : (n + 1) % 2 = 0 := by omega
        rw [if_neg hnne, if_pos hn1]; push_cast; ring
  intro n
  have hL : P10001175269920316629.a n = Int.lor (((3 * n : ℕ)) : ℤ) 1 := by
    simp only [P10001175269920316629.a, SequenceMachineLib.memo_apply]
    congr 1
    push_cast
    ring
  have hR : A047241 (n + 1) = A047241.P5476610723129142598.a n := by
    simp only [A047241, Nat.add_sub_cancel]
  rw [hL, hR, hb n, hlorInt (3 * n)]
  by_cases hn : n % 2 = 0
  · have h3 : (3 * n) % 2 = 0 := by omega
    rw [if_pos h3, if_pos hn]; push_cast; ring
  · have h3 : ¬ (3 * n) % 2 = 0 := by omega
    rw [if_neg h3, if_neg hn]; push_cast; ring
