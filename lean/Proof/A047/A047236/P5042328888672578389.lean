import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(gcd(3, n)/2+2*n)` -/
theorem A047236.P5042328888672578389.correct : A047236.P5042328888672578389.Spec := by
  unfold P5042328888672578389.Spec
  intro n
  have hf : ∀ m : ℕ, ⌊(Nat.gcd 3 m : ℚ) / 2 + (2 * m : ℚ)⌋ = 2 * (m : ℤ) + (if 3 ∣ m then (1 : ℤ) else 0) := by
    intro m
    have hdvd : Nat.gcd 3 m ∣ 3 := Nat.gcd_dvd_left 3 m
    have hp : Nat.Prime 3 := by norm_num
    have hcases : Nat.gcd 3 m = 1 ∨ Nat.gcd 3 m = 3 := hp.eq_one_or_self_of_dvd _ hdvd
    rcases hcases with hg | hg
    · have hnd : ¬ 3 ∣ m := by
        intro hd
        have h3 : 3 ∣ Nat.gcd 3 m := Nat.dvd_gcd (dvd_refl 3) hd
        rw [hg] at h3
        norm_num at h3
      rw [hg, if_neg hnd]
      simp only [add_zero]
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    · have hd : 3 ∣ m := by
        have h3 : Nat.gcd 3 m ∣ m := Nat.gcd_dvd_right 3 m
        rw [hg] at h3
        exact h3
      rw [hg, if_pos hd]
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
  have hbase : ∀ m : ℕ, m < 4 → A047236.P292911758985986532.a m = ⌊(Nat.gcd 3 m : ℚ) / 2 + (2 * m : ℚ)⌋ := by
    intro m hm
    interval_cases m <;> norm_num [A047236.P292911758985986532.a, SequenceMachineLib.rec_of_lt, hf]
  have hstep : ∀ m : ℕ, 4 ≤ m → A047236.P292911758985986532.a m = A047236.P292911758985986532.a (m - 1) + A047236.P292911758985986532.a (m - 3) - A047236.P292911758985986532.a (m - 4) := by
    intro m hm
    simp only [A047236.P292911758985986532.a]
    rw [SequenceMachineLib.rec_of_le [1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by show 4 ≤ m; omega)]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hbound : ∀ N n : ℕ, n ≤ N → A047236.P292911758985986532.a n = ⌊(Nat.gcd 3 n : ℚ) / 2 + (2 * n : ℚ)⌋ := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      exact hbase 0 (by norm_num)
    | succ N IH =>
      intro n hn
      by_cases hlt : n < 4
      · exact hbase n hlt
      · have hn4 : 4 ≤ n := by omega
        have hd3 : (3 ∣ n - 3) ↔ 3 ∣ n := by omega
        have hd4 : (3 ∣ n - 4) ↔ 3 ∣ n - 1 := by omega
        have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
        have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [hstep n hn4, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega), hf n, hf (n - 1), hf (n - 3), hf (n - 4), c1, c3, c4]
        simp only [hd3, hd4]
        ring
  have key : ∀ m : ℕ, A047236.P292911758985986532.a m = ⌊(Nat.gcd 3 m : ℚ) / 2 + (2 * m : ℚ)⌋ := fun m => hbound m m le_rfl
  simp only [P5042328888672578389.a, A047236, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact (key n).symm
