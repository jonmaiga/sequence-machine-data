import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-C(gcd(3, 1-n), 3)` -/
theorem A047234.P13994504665656036274.correct : A047234.P13994504665656036274.Spec := by
  intro n
  have hgcd : ∀ k : ℕ, Int.gcd 3 (1 - (k : ℤ)) = if k % 3 = 1 then 3 else 1 := by
    intro k
    have hdiv : 3 ∣ Int.natAbs (1 - (k : ℤ)) ↔ k % 3 = 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hnat : Int.natAbs (1 - (k : ℤ)) = k - 1 := by
          have h : (1 - (k : ℤ)) = -(((k - 1 : ℕ) : ℤ)) := by omega
          rw [h]
          simp
        rw [hnat]
        omega
    have hgcd_eq : Int.gcd 3 (1 - (k : ℤ)) = Nat.gcd 3 (Int.natAbs (1 - (k : ℤ))) := rfl
    rw [hgcd_eq]
    by_cases hk : k % 3 = 1
    · rw [if_pos hk]
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left _ _
      · exact Nat.dvd_gcd dvd_rfl (hdiv.mpr hk)
    · rw [if_neg hk]
      have hdvd3 : Nat.gcd 3 (Int.natAbs (1 - (k : ℤ))) ∣ 3 := Nat.gcd_dvd_left _ _
      have hcases := (Nat.dvd_prime (show Nat.Prime 3 by norm_num)).mp hdvd3
      rcases hcases with h1 | h3
      · exact h1
      · exfalso
        apply hk
        apply hdiv.mp
        have hgdvd := Nat.gcd_dvd_right 3 (Int.natAbs (1 - (k : ℤ)))
        rw [h3] at hgdvd
        exact hgdvd
  have hf : ∀ k : ℕ, P13994504665656036274.a k = 2 * (k : ℤ) - (if k % 3 = 1 then (1 : ℤ) else 0) := by
    intro k
    have hc1 : Nat.choose 1 3 = 0 := by decide
    have hc3 : Nat.choose 3 3 = 1 := by decide
    simp only [P13994504665656036274.a, SequenceMachineLib.memo_apply, hgcd k]
    split_ifs <;> simp [hc1, hc3]
  have hb0 : A047234.P14533108991925136628.a 0 = 0 := by
    simp only [A047234.P14533108991925136628.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by norm_num)] <;> rfl
  have hb1 : A047234.P14533108991925136628.a 1 = 1 := by
    simp only [A047234.P14533108991925136628.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by norm_num)] <;> rfl
  have hb2 : A047234.P14533108991925136628.a 2 = 4 := by
    simp only [A047234.P14533108991925136628.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by norm_num)] <;> rfl
  have hb3 : A047234.P14533108991925136628.a 3 = 6 := by
    simp only [A047234.P14533108991925136628.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by norm_num)] <;> rfl
  have H : ∀ m : ℕ, A047234.P14533108991925136628.a m = P13994504665656036274.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [hf, hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have hrec : A047234.P14533108991925136628.a m = A047234.P14533108991925136628.a (m - 1) + A047234.P14533108991925136628.a (m - 3) - A047234.P14533108991925136628.a (m - 4) := by
          simp only [A047234.P14533108991925136628.a]
          rw [SequenceMachineLib.rec_of_le _ _ (show ([0, 1, 4, 6] : List ℤ).length ≤ m by simpa using hm4)]
          dsimp only []
          rw [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega), if_pos (show m - 4 < m by omega)]
        have e1 : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by simp [Nat.cast_sub (show 1 ≤ m by omega)]
        have e3 : (((m - 3 : ℕ) : ℤ)) = (m : ℤ) - 3 := by simp [Nat.cast_sub (show 3 ≤ m by omega)]
        have e4 : (((m - 4 : ℕ) : ℤ)) = (m : ℤ) - 4 := by simp [Nat.cast_sub (show 4 ≤ m by omega)]
        rw [hrec, IH (m - 1) (by omega), IH (m - 3) (by omega), IH (m - 4) (by omega), hf m, hf (m - 1), hf (m - 3), hf (m - 4), e1, e3, e4]
        have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hmod with h | h | h
        · rw [if_neg (show ¬ m % 3 = 1 by omega), if_neg (show ¬ (m - 1) % 3 = 1 by omega), if_neg (show ¬ (m - 3) % 3 = 1 by omega), if_neg (show ¬ (m - 4) % 3 = 1 by omega)]
          omega
        · rw [if_pos (show m % 3 = 1 by omega), if_neg (show ¬ (m - 1) % 3 = 1 by omega), if_pos (show (m - 3) % 3 = 1 by omega), if_neg (show ¬ (m - 4) % 3 = 1 by omega)]
          omega
        · rw [if_neg (show ¬ m % 3 = 1 by omega), if_pos (show (m - 1) % 3 = 1 by omega), if_neg (show ¬ (m - 3) % 3 = 1 by omega), if_pos (show (m - 4) % 3 = 1 by omega)]
          omega
  have htarget : A047234 (n + 1) = A047234.P14533108991925136628.a n := by
    simp only [A047234, Nat.add_sub_cancel]
  rw [htarget]
  exact (H n).symm
