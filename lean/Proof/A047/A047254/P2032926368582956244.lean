import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `char[lcm(3, n)]+n+1+n` -/
theorem A047254.P2032926368582956244.correct : A047254.P2032926368582956244.Spec := by
  intro n
  classical
  have hf1 : ∀ j, P2032926368582956244.f1 j = Nat.lcm 3 j := by
    intro j
    simp only [P2032926368582956244.f1, SequenceMachineLib.memo_apply]
  have hexiff : (∃ j, P2032926368582956244.f1 j = n) ↔ 3 ∣ n := by
    constructor
    · rintro ⟨j, hj⟩
      rw [hf1 j] at hj
      rw [← hj]
      exact Nat.dvd_lcm_left 3 j
    · intro h
      have hlcm : Nat.lcm 3 n = n := by
        first
          | exact Nat.lcm_eq_right h
          | exact Nat.dvd_antisymm (Nat.lcm_dvd_iff.mpr ⟨h, dvd_rfl⟩) Nat.dvd_lcm_right
      exact ⟨n, by rw [hf1 n]; exact hlcm⟩
  have ha : (P2032926368582956244.a n : ℤ) =
      if 3 ∣ n then 2 * (n : ℤ) + 2 else 2 * (n : ℤ) + 1 := by
    simp only [P2032926368582956244.a, SequenceMachineLib.memo_apply]
    by_cases h : 3 ∣ n
    · rw [if_pos (hexiff.mpr h), if_pos h]
      push_cast
      ring
    · rw [if_neg (fun hh => h (hexiff.mp hh)), if_neg h]
      push_cast
      ring
  have hmain : ∀ n, P975492896153018350.a n =
      if 3 ∣ n then 2 * (n : ℤ) + 2 else 2 * (n : ℤ) + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · have h0 : P975492896153018350.a 0 = 2 :=
          SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
        have h1 : P975492896153018350.a 1 = 3 :=
          SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
        have h2 : P975492896153018350.a 2 = 5 :=
          SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
        have h3 : P975492896153018350.a 3 = 8 :=
          SequenceMachineLib.rec_of_lt ([2, 3, 5, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
        interval_cases n <;> simp only [h0, h1, h2, h3] <;> norm_num
      · obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
        have hstep : P975492896153018350.a (t + 4) =
            P975492896153018350.a (t + 3) + P975492896153018350.a (t + 1) -
              P975492896153018350.a t := by
          have h := SequenceMachineLib.rec_of_le ([2, 3, 5, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := t + 4)
            (by exact Nat.le_add_left 4 t)
          simp only [show t + 4 - 1 = t + 3 by omega, show t + 4 - 3 = t + 1 by omega,
            show t + 4 - 4 = t by omega, if_pos (show t + 3 < t + 4 by omega),
            if_pos (show t + 1 < t + 4 by omega), if_pos (show t < t + 4 by omega)] at h
          exact h
        rw [hstep, ih (t + 3) (by omega), ih (t + 1) (by omega), ih t (by omega)]
        have hmod : (t + 4) % 3 = 0 ∨ (t + 4) % 3 = 1 ∨ (t + 4) % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · have d_main : 3 ∣ t + 4 := by omega
          have d1 : 3 ∣ t + 1 := by omega
          have nd3 : ¬ 3 ∣ t + 3 := by omega
          have ndt : ¬ 3 ∣ t := by omega
          rw [if_neg nd3, if_pos d1, if_neg ndt, if_pos d_main]
          push_cast
          ring
        · have nd_main : ¬ 3 ∣ t + 4 := by omega
          have nd1 : ¬ 3 ∣ t + 1 := by omega
          have d3 : 3 ∣ t + 3 := by omega
          have dt : 3 ∣ t := by omega
          rw [if_pos d3, if_neg nd1, if_pos dt, if_neg nd_main]
          push_cast
          ring
        · have nd_main : ¬ 3 ∣ t + 4 := by omega
          have nd1 : ¬ 3 ∣ t + 1 := by omega
          have nd3 : ¬ 3 ∣ t + 3 := by omega
          have ndt : ¬ 3 ∣ t := by omega
          rw [if_neg nd3, if_neg nd1, if_neg ndt, if_neg nd_main]
          push_cast
          ring
  rw [ha]
  have hA : A047254 (n + 1) = P975492896153018350.a n := by
    simp [A047254]
  rw [hA, hmain n]
