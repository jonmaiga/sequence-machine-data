import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[lcm(5, n²+n), (n+1)²]` -/
theorem A047208.P2138496554652694874.correct : A047208.P2138496554652694874.Spec := by
  intro n
  have hb : ∀ n, P14497428806713299572.a n = 5 * (n / 2) + 4 * (n % 2) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n IH
    by_cases hn : n < 2
    · show SequenceMachineLib.rec [0, 4] (fun n a => a (n - 2) + 5) n = 5 * (n / 2) + 4 * (n % 2)
      have hlen : n < [0, 4].length := hn
      rw [SequenceMachineLib.rec_of_lt _ _ hlen]
      interval_cases n <;> rfl
    · have h2 : 2 ≤ n := by omega
      show SequenceMachineLib.rec [0, 4] (fun n a => a (n - 2) + 5) n = 5 * (n / 2) + 4 * (n % 2)
      have hlen : [0, 4].length ≤ n := h2
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      show (if n - 2 < n then P14497428806713299572.a (n - 2) else 0) + 5 = 5 * (n / 2) + 4 * (n % 2)
      rw [if_pos (by omega)]
      rw [IH (n - 2) (by omega)]
      omega
  have hf1 : ∀ j, P2138496554652694874.f1 j = Nat.lcm 5 (j ^ 2 + j) := by
    intro j
    simp only [P2138496554652694874.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j, P2138496554652694874.f2 j = (j + 1) ^ 2 := by
    intro j
    simp only [P2138496554652694874.f2, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ j, (P2138496554652694874.f1 j < P2138496554652694874.f2 j) ↔ j % 5 = 0 ∨ j % 5 = 4 := by
    intro j
    rw [hf1 j, hf2 j]
    have hX : j ^ 2 + j = j * (j + 1) := by ring
    have h5 : Nat.Prime 5 := by norm_num
    have hdiviff : (5 ∣ j ^ 2 + j) ↔ j % 5 = 0 ∨ j % 5 = 4 := by
      rw [hX, h5.dvd_mul]
      omega
    by_cases hdvd : 5 ∣ j ^ 2 + j
    · have hlcm : Nat.lcm 5 (j ^ 2 + j) = j ^ 2 + j :=
        Nat.dvd_antisymm (Nat.lcm_dvd hdvd (dvd_refl _)) (Nat.dvd_lcm_right 5 _)
      rw [hlcm]
      constructor
      · intro _
        exact hdiviff.mp hdvd
      · intro _
        rw [hX]
        have hpow : (j + 1) ^ 2 = (j + 1) * (j + 1) := by ring
        rw [hpow]
        exact mul_lt_mul_of_pos_right (by omega) (by omega)
    · have hj0 : j ≠ 0 := by
        intro hj
        apply hdvd
        rw [hj]
        simp
      have hgcd : Nat.gcd 5 (j ^ 2 + j) = 1 := by
        have hgcdvd : Nat.gcd 5 (j ^ 2 + j) ∣ 5 := Nat.gcd_dvd_left 5 _
        rcases h5.eq_one_or_self_of_dvd _ hgcdvd with h | h
        · exact h
        · exfalso
          apply hdvd
          rw [← h]
          exact Nat.gcd_dvd_right 5 _
      have hlcm : Nat.lcm 5 (j ^ 2 + j) = 5 * (j ^ 2 + j) := by simp [Nat.lcm, hgcd]
      rw [hlcm, hX]
      constructor
      · intro hlt
        exfalso
        have hj1 : 1 ≤ j := by omega
        have hle : (j + 1) * (j + 1) ≤ 5 * (j * (j + 1)) := by
          calc (j + 1) * (j + 1) ≤ (j + 1) * (5 * j) :=
                Nat.mul_le_mul (le_refl (j + 1)) (show j + 1 ≤ 5 * j by omega)
            _ = 5 * (j * (j + 1)) := by ring
        have hpow : (j + 1) ^ 2 = (j + 1) * (j + 1) := by ring
        rw [hpow] at hlt
        omega
      · intro h
        exfalso
        exact hdvd (hdiviff.mpr h)
  have hcount : ∀ m, Nat.count (fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) m = 2 * (m / 5) + (if m % 5 = 0 then 0 else 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 5 = 0 ∨ m % 5 = 4
      · have hpm : (fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        split_ifs <;> omega
      · have hpm : ¬ (fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) m := by
          intro h
          exact hm ((hp_iff m).mp h)
        rw [if_neg hpm]
        split_ifs <;> omega
  have hpC : (fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) (5 * (n / 2) + 4 * (n % 2)) := by
    apply (hp_iff _).mpr
    by_cases hr : n % 2 = 0
    · left
      omega
    · right
      have hr1 : n % 2 = 1 := by omega
      omega
  have hcountC : Nat.count (fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) (5 * (n / 2) + 4 * (n % 2)) = n := by
    rw [hcount]
    by_cases hr : n % 2 = 0
    · split_ifs <;> omega
    · have hr1 : n % 2 = 1 := by omega
      split_ifs <;> omega
  have hnth : Nat.nth (fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) n = 5 * (n / 2) + 4 * (n % 2) := by
    have h := Nat.nth_count (p := fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : P2138496554652694874.a n =
      Nat.nth (fun j => P2138496554652694874.f1 j < P2138496554652694874.f2 j) n := by
    simp only [P2138496554652694874.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [ha_eq, hnth]
  simp only [A047208, Nat.add_sub_cancel, hb n]
