import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[2*n, lcm(12, n-1)]` -/
theorem A047248.P10504340602049509097.correct : A047248.P10504340602049509097.Spec := by
  intro n
  have hb0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = ((0 + (0 + 4) / 5 : ℕ) : ℤ) := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = ((1 + (1 + 4) / 5 : ℕ) : ℤ) := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0] <;> norm_num
  have hb2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = ((2 + (2 + 4) / 5 : ℕ) : ℤ) := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1] <;> norm_num
  have hb3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = ((3 + (3 + 4) / 5 : ℕ) : ℤ) := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2] <;> norm_num
  have hb4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = ((4 + (4 + 4) / 5 : ℕ) : ℤ) := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3] <;> norm_num
  have hb5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = ((5 + (5 + 4) / 5 : ℕ) : ℤ) := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4] <;> norm_num
  have hb : ∀ m, SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m = ((m + (m + 4) / 5 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m IH
    by_cases hm : m < 6
    · interval_cases m <;> simp [hb0, hb1, hb2, hb3, hb4, hb5]
    · have hm6 : 6 ≤ m := by omega
      have hrec : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m = SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 1) + SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 5) - SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 6) := by
        have h := SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m (by show 6 ≤ m; omega) (by show 7 ≤ m + 1; omega)
        rw [h]
        simp [Finset.sum_range_succ] <;> ring
      rw [hrec, IH (m - 1) (by omega), IH (m - 5) (by omega), IH (m - 6) (by omega)]
      omega
  have hf1 : ∀ j, P10504340602049509097.f1 j = 2 * j := by
    intro j
    simp only [P10504340602049509097.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j, P10504340602049509097.f2 j = Int.lcm 12 ((j : ℤ) - 1) := by
    intro j
    simp only [P10504340602049509097.f2, SequenceMachineLib.memo_apply]
  have hInt : ∀ j : ℕ, Int.lcm 12 ((j : ℤ) - 1) = Nat.lcm 12 ((j : ℤ) - 1).natAbs := fun j => rfl
  have hp_iff : ∀ j, (P10504340602049509097.f1 j < P10504340602049509097.f2 j) ↔ j % 6 ≠ 1 := by
    intro j
    rw [hf1 j, hf2 j, hInt j]
    rcases lt_or_ge j 2 with hj | hj
    · interval_cases j <;> decide
    · have hnatAbs : ((j : ℤ) - 1).natAbs = j - 1 := by
        have hcast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
        simp [hcast]
      rw [hnatAbs]
      constructor
      · intro hlt hmod
        have h6dvd : 6 ∣ (j - 1) := Nat.dvd_of_mod_eq_zero (by omega)
        have hlcm_dvd : Nat.lcm 12 (j - 1) ∣ 2 * (j - 1) := by
          apply Nat.lcm_dvd
          · obtain ⟨k, hk⟩ := h6dvd
            use k
            omega
          · exact ⟨2, by ring⟩
        have hlcm_le : Nat.lcm 12 (j - 1) ≤ 2 * (j - 1) :=
          Nat.le_of_dvd (by omega) hlcm_dvd
        have hcontra : 2 * j < 2 * (j - 1) := lt_of_lt_of_le hlt hlcm_le
        omega
      · intro hmod
        by_cases hsmall : j ≤ 3
        · interval_cases j <;> decide
        · have hm : 3 ≤ j - 1 := by omega
          have h6not : ¬ 6 ∣ (j - 1) := by
            rw [Nat.dvd_iff_mod_eq_zero]
            omega
          have aux : ∀ g : ℕ, g ∣ 12 → ¬ 6 ∣ g → 1 ≤ g → g ≤ 12 →
              g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by
            intro g hg hg6 hpos hle
            interval_cases g <;> revert hg hg6 <;> decide
          have hgpos : 0 < Nat.gcd 12 (j - 1) :=
            Nat.gcd_pos_of_pos_left _ (by norm_num)
          have hg_cases : Nat.gcd 12 (j - 1) = 1 ∨ Nat.gcd 12 (j - 1) = 2 ∨
              Nat.gcd 12 (j - 1) = 3 ∨ Nat.gcd 12 (j - 1) = 4 :=
            aux _ (Nat.gcd_dvd_left 12 (j - 1))
              (fun h6g => h6not (dvd_trans h6g (Nat.gcd_dvd_right 12 (j - 1))))
              hgpos (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 12 (j - 1)))
          have hlcm_def : Nat.lcm 12 (j - 1) = 12 * (j - 1) / Nat.gcd 12 (j - 1) := rfl
          rcases hg_cases with hg | hg | hg | hg <;> rw [hlcm_def, hg] <;> omega
  have hcount : ∀ m, Nat.count (fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) m = m - (m + 4) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 1
      · have hpm : ¬ (fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) m := by
          intro h
          exact ((hp_iff m).mp h) hm
        rw [if_neg hpm]
        omega
      · have hpm : (fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : (fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) (n + (n + 4) / 5) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) (n + (n + 4) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) n = n + (n + 4) / 5 := by
    have h := Nat.nth_count (p := fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : P10504340602049509097.a n =
      Nat.nth (fun j => P10504340602049509097.f1 j < P10504340602049509097.f2 j) n := by
    simp only [P10504340602049509097.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [ha_eq, hnth]
  simp only [A047248, P18055925771588462977.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact (hb n).symm
