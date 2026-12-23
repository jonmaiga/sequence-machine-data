import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*n+2*gcd(2, n)` -/
theorem A047257.P6112912302340466120.correct : A047257.P6112912302340466120.Spec := by
  intro n
  have hgpos : 0 < Nat.gcd 2 n := by
    apply Nat.gcd_pos_of_pos_left
    norm_num
  have hle : Nat.gcd 2 n ≤ 2 :=
    Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 n)
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hgcd : Nat.gcd 2 n = 2 := by
      have hdvd : 2 ∣ Nat.gcd 2 n := by
        apply Nat.dvd_gcd
        · exact dvd_rfl
        · rw [hk]
          exact ⟨k, by ring⟩
      have hge : 2 ≤ Nat.gcd 2 n := Nat.le_of_dvd hgpos hdvd
      omega
    have hpow : (-1 : ℤ) ^ (n + 1) = -1 := by
      rw [hk]
      have h1 : k + k + 1 = 2 * k + 1 := by ring
      rw [h1, pow_succ, pow_mul]
      norm_num
    simp only [P6112912302340466120.a, A047257,
      A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hgcd, hpow]
    push_cast
    ring
  · have hnot : ¬ 2 ∣ n := by
      rw [hk]
      rintro ⟨m, hm⟩
      omega
    have hgcd : Nat.gcd 2 n = 1 := by
      have hne2 : Nat.gcd 2 n ≠ 2 := by
        intro h
        apply hnot
        have hd := Nat.gcd_dvd_right 2 n
        rw [h] at hd
        exact hd
      omega
    have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
      rw [hk]
      have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [h1, pow_mul]
      norm_num
    simp only [P6112912302340466120.a, A047257,
      A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hgcd, hpow]
    push_cast
    ring
