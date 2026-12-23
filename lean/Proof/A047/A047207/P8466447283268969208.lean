import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[2*n, lcm(10, 2-n)]` -/
theorem A047207.P8466447283268969208.correct : A047207.P8466447283268969208.Spec := by
  intro n
  have hb : ∀ n, P5182596554560112218.a n = ((n + (n + 2) / 4 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n IH
    by_cases hn : n < 5
    · show SequenceMachineLib.rec ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n = ((n + (n + 2) / 4 : ℕ) : ℤ)
      have hlen : n < ([0, 1, 3, 4, 5] : List ℤ).length := by simpa using hn
      rw [SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen]
      interval_cases n <;> rfl
    · have hn5 : 5 ≤ n := by omega
      show SequenceMachineLib.rec ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n = ((n + (n + 2) / 4 : ℕ) : ℤ)
      have hlen : ([0, 1, 3, 4, 5] : List ℤ).length ≤ n := by simpa using hn5
      rw [SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen]
      show (if n - 1 < n then P5182596554560112218.a (n - 1) else 0) + (if n - 4 < n then P5182596554560112218.a (n - 4) else 0) - (if n - 5 < n then P5182596554560112218.a (n - 5) else 0) = ((n + (n + 2) / 4 : ℕ) : ℤ)
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
      omega
  have hf1 : ∀ j, P8466447283268969208.f1 j = 2 * j := by
    intro j
    simp only [P8466447283268969208.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j, P8466447283268969208.f2 j = Nat.lcm 10 (2 - (j : ℤ)).natAbs := by
    intro j
    simp [P8466447283268969208.f2, Int.lcm]
  have hp_iff : ∀ j, (P8466447283268969208.f1 j < P8466447283268969208.f2 j) ↔ j % 5 ≠ 2 := by
    intro j
    rw [hf1 j, hf2 j]
    by_cases hj : j < 4
    · interval_cases j <;> decide
    · have hj4 : 4 ≤ j := by omega
      have hcast : (((j - 2 : ℕ) : ℤ)) = (j : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ j)]
        simp
      have he : (2 - (j : ℤ)).natAbs = j - 2 := by
        have h2eq : (2 - (j : ℤ)) = -(((j - 2 : ℕ) : ℤ)) := by
          rw [hcast]
          ring
        rw [h2eq]
        simp
      rw [he]
      constructor
      · intro hlt hmod
        have h5dvd : 5 ∣ j - 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        obtain ⟨k, hk⟩ := h5dvd
        have hdvd : Nat.lcm 10 (j - 2) ∣ 2 * (j - 2) := by
          apply Nat.lcm_dvd
          · rw [hk]
            exact ⟨k, by ring⟩
          · exact ⟨2, by ring⟩
        have hle : Nat.lcm 10 (j - 2) ≤ 2 * (j - 2) := Nat.le_of_dvd (by omega) hdvd
        omega
      · intro hmod
        have h5n : ¬ 5 ∣ j - 2 := by
          intro h
          apply hmod
          have h0 := Nat.dvd_iff_mod_eq_zero.mp h
          omega
        have hprime : Nat.Prime 5 := by norm_num
        have hgcdvd : Nat.gcd 5 (j - 2) ∣ 5 := Nat.gcd_dvd_left 5 (j - 2)
        have hgcd : Nat.gcd 5 (j - 2) = 1 := by
          rcases Nat.Prime.eq_one_or_self_of_dvd hprime _ hgcdvd with h | h
          · exact h
          · exfalso
            apply h5n
            rw [← h]
            exact Nat.gcd_dvd_right 5 (j - 2)
        have hlcm5 : Nat.lcm 5 (j - 2) = 5 * (j - 2) := by simp [Nat.lcm, hgcd]
        have hdvd5 : 5 * (j - 2) ∣ Nat.lcm 10 (j - 2) := by
          rw [← hlcm5]
          apply Nat.lcm_dvd
          · exact dvd_trans (by norm_num : 5 ∣ 10) (Nat.dvd_lcm_left 10 (j - 2))
          · exact Nat.dvd_lcm_right 10 (j - 2)
        have hpos : 0 < Nat.lcm 10 (j - 2) := by
          apply Nat.lcm_pos <;> omega
        have hle : 5 * (j - 2) ≤ Nat.lcm 10 (j - 2) := Nat.le_of_dvd hpos hdvd5
        omega
  have hcount : ∀ m, Nat.count (fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) m = m - (m + 2) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 5 = 2
      · have hpm : ¬ (fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) m := by
          intro h
          exact ((hp_iff m).mp h) hm
        rw [if_neg hpm]
        omega
      · have hpm : (fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : (fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) (n + (n + 2) / 4) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) (n + (n + 2) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) n = n + (n + 2) / 4 := by
    have h := Nat.nth_count (p := fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : P8466447283268969208.a n =
      Nat.nth (fun j => P8466447283268969208.f1 j < P8466447283268969208.f2 j) n := by
    simp only [P8466447283268969208.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [ha_eq, hnth]
  simp only [A047207, Nat.add_sub_cancel, hb n]
