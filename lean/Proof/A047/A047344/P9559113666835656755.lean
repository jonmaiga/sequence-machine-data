import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[log2(gcd(8, 2*n))]-3` -/
theorem A047344.P9559113666835656755.correct : A047344.P9559113666835656755.Spec := by
  intro n
  have hf_period : ∀ m, P9559113666835656755.f1 (m + 4) = P9559113666835656755.f1 m := by
    intro m
    have hgcd : Nat.gcd 8 (2 * (m + 4)) = Nat.gcd 8 (2 * m) := by
      apply Nat.dvd_antisymm
      · apply Nat.dvd_gcd
        · exact Nat.gcd_dvd_left 8 _
        · obtain ⟨a, ha⟩ := Nat.gcd_dvd_right 8 (2 * (m + 4))
          obtain ⟨b, hb⟩ := Nat.gcd_dvd_left 8 (2 * (m + 4))
          have hdpos : 0 < Nat.gcd 8 (2 * (m + 4)) := by
            by_contra hcon
            push_neg at hcon
            have hz : Nat.gcd 8 (2 * (m + 4)) = 0 := by omega
            rw [hz] at hb
            simp at hb
          have hba : b ≤ a := by
            by_contra hcon
            push_neg at hcon
            have hlt : Nat.gcd 8 (2 * (m + 4)) * a < Nat.gcd 8 (2 * (m + 4)) * b :=
              mul_lt_mul_of_pos_left hcon hdpos
            rw [← ha, ← hb] at hlt
            omega
          obtain ⟨c, hc⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
          use c
          have hexp : Nat.gcd 8 (2 * (m + 4)) * a =
              Nat.gcd 8 (2 * (m + 4)) * b + Nat.gcd 8 (2 * (m + 4)) * c := by
            rw [hc]
            ring
          omega
      · apply Nat.dvd_gcd
        · exact Nat.gcd_dvd_left 8 _
        · obtain ⟨a, ha⟩ := Nat.gcd_dvd_right 8 (2 * m)
          obtain ⟨b, hb⟩ := Nat.gcd_dvd_left 8 (2 * m)
          use a + b
          rw [show Nat.gcd 8 (2 * m) * (a + b) =
            Nat.gcd 8 (2 * m) * a + Nat.gcd 8 (2 * m) * b by ring]
          omega
    simp [P9559113666835656755.f1, hgcd]
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.logb_pow, hlog2]
    norm_num
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.logb_pow, hlog2]
    norm_num
  have hf0 : P9559113666835656755.f1 0 = 3 := by
    have hg : Nat.gcd 8 (2 * 0) = 8 := by decide
    simp [P9559113666835656755.f1, hg, hlog8]
  have hf1 : P9559113666835656755.f1 1 = 1 := by
    have hg : Nat.gcd 8 (2 * 1) = 2 := by decide
    simp [P9559113666835656755.f1, hg, hlog2]
  have hf2 : P9559113666835656755.f1 2 = 2 := by
    have hg : Nat.gcd 8 (2 * 2) = 4 := by decide
    simp [P9559113666835656755.f1, hg, hlog4]
  have hf3 : P9559113666835656755.f1 3 = 1 := by
    have hg : Nat.gcd 8 (2 * 3) = 2 := by decide
    simp [P9559113666835656755.f1, hg, hlog2]
  have hf4 : P9559113666835656755.f1 4 = 3 := by
    have hg : Nat.gcd 8 (2 * 4) = 8 := by decide
    simp [P9559113666835656755.f1, hg, hlog8]
  have hc0 : P8669376299546858076.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P8669376299546858076.a] using h
  have hc1 : P8669376299546858076.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P8669376299546858076.a] using h
  have hc2 : P8669376299546858076.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P8669376299546858076.a] using h
  have hc3 : P8669376299546858076.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P8669376299546858076.a] using h
  have hc4 : P8669376299546858076.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P8669376299546858076.a] using h
  have hA : ∀ k, (A047344 (k + 1) : ℝ) = (P8669376299546858076.a k : ℝ) := by
    intro k
    simp [A047344]
  have ha_succ : ∀ k, P9559113666835656755.a (k + 1) =
      P9559113666835656755.a k + P9559113666835656755.f1 (k + 1) := by
    intro k
    have hsum := Finset.sum_range_succ (fun j => P9559113666835656755.f1 j) (k + 1)
    simp only [P9559113666835656755.a, SequenceMachineLib.memo_apply]
    rw [hsum]
    ring
  have key : ∀ n, (∀ m, m < n →
      P9559113666835656755.a m = (A047344 (m + 1) : ℝ)) →
      P9559113666835656755.a n = (A047344 (n + 1) : ℝ) := by
    intro n ih
    rcases lt_or_ge n 5 with hn | hn
    · interval_cases n <;> simp [P9559113666835656755.a, A047344,
        Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hc0, hc1, hc2, hc3, hc4] <;> norm_num
    · have ih1 : P9559113666835656755.a (n - 1) = (P8669376299546858076.a (n - 1) : ℝ) := by
        have h := ih (n - 1) (by omega)
        rwa [hA (n - 1)] at h
      have ih4 : P9559113666835656755.a (n - 4) = (P8669376299546858076.a (n - 4) : ℝ) := by
        have h := ih (n - 4) (by omega)
        rwa [hA (n - 4)] at h
      have ih5 : P9559113666835656755.a (n - 5) = (P8669376299546858076.a (n - 5) : ℝ) := by
        have h := ih (n - 5) (by omega)
        rwa [hA (n - 5)] at h
      have hrec : P8669376299546858076.a n = P8669376299546858076.a (n - 1) +
          P8669376299546858076.a (n - 4) - P8669376299546858076.a (n - 5) := by
        have hlen : ([0, 1, 3, 4, 7] : List ℤ).length ≤ n := by
          show 5 ≤ n
          omega
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
        simp only [P8669376299546858076.a, h,
          if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
          if_pos (show n - 5 < n by omega)]
      have hrecR : (P8669376299546858076.a n : ℝ) = (P8669376299546858076.a (n - 1) : ℝ) +
          (P8669376299546858076.a (n - 4) : ℝ) - (P8669376299546858076.a (n - 5) : ℝ) := by
        rw [hrec]
        push_cast
        ring
      have stepn : P9559113666835656755.a n =
          P9559113666835656755.a (n - 1) + P9559113666835656755.f1 n := by
        have h := ha_succ (n - 1)
        rwa [show n - 1 + 1 = n by omega] at h
      have step4 : P9559113666835656755.a (n - 4) =
          P9559113666835656755.a (n - 5) + P9559113666835656755.f1 (n - 4) := by
        have h := ha_succ (n - 5)
        rwa [show n - 5 + 1 = n - 4 by omega] at h
      have hper : P9559113666835656755.f1 n = P9559113666835656755.f1 (n - 4) := by
        have h := hf_period (n - 4)
        rwa [show n - 4 + 4 = n by omega] at h
      rw [hA n]
      linarith [ih1, ih4, ih5, stepn, step4, hper, hrecR]
  exact Nat.strong_induction_on n key
