import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A109007(n)+A047375(n+1)` -/
theorem A047327.P16745298110042966672.correct : A047327.P16745298110042966672.Spec := by
  intro n
  have hgcd : ∀ k : ℕ, Nat.gcd k 3 = if 3 ∣ k then 3 else 1 := by
    intro k
    have hp3 : Nat.Prime 3 := by norm_num
    by_cases hk : 3 ∣ k
    · rw [if_pos hk]
      have h3dvd : 3 ∣ Nat.gcd k 3 := Nat.dvd_gcd hk (dvd_refl 3)
      rcases hp3.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right k 3) with h | h
      · exfalso
        rw [h] at h3dvd
        norm_num at h3dvd
      · exact h
    · rw [if_neg hk]
      rcases hp3.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right k 3) with h | h
      · exact h
      · exfalso
        apply hk
        rw [← h]
        exact Nat.gcd_dvd_left k 3
  have hmain : ∀ n, SequenceMachineLib.rec [(3 : ℤ), 5, 6, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      SequenceMachineLib.rec [(0 : ℤ), 4, 5, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n + (Nat.gcd n 3 : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num), SequenceMachineLib.rec_of_lt _ _ (by norm_num)] <;> norm_num [hgcd]
      · have hn4 : 4 ≤ n := by omega
        have hlenP : [(3 : ℤ), 5, 6, 10].length ≤ n := by
          show 4 ≤ n
          omega
        have hlenQ : [(0 : ℤ), 4, 5, 7].length ≤ n := by
          show 4 ≤ n
          omega
        have hP : SequenceMachineLib.rec [(3 : ℤ), 5, 6, 10]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
            SequenceMachineLib.rec [(3 : ℤ), 5, 6, 10]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
            SequenceMachineLib.rec [(3 : ℤ), 5, 6, 10]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
            SequenceMachineLib.rec [(3 : ℤ), 5, 6, 10]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4) := by
          rw [SequenceMachineLib.rec_of_le _ _ hlenP]
          dsimp only
          rw [if_pos (by omega : n - 1 < n), if_pos (by omega : n - 3 < n), if_pos (by omega : n - 4 < n)]
        have hQ : SequenceMachineLib.rec [(0 : ℤ), 4, 5, 7]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
            SequenceMachineLib.rec [(0 : ℤ), 4, 5, 7]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
            SequenceMachineLib.rec [(0 : ℤ), 4, 5, 7]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
            SequenceMachineLib.rec [(0 : ℤ), 4, 5, 7]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4) := by
          rw [SequenceMachineLib.rec_of_le _ _ hlenQ]
          dsimp only
          rw [if_pos (by omega : n - 1 < n), if_pos (by omega : n - 3 < n), if_pos (by omega : n - 4 < n)]
        have hgA : Nat.gcd (n - 1) 3 = Nat.gcd (n - 4) 3 := by
          rw [hgcd (n - 1), hgcd (n - 4)]
          by_cases hd : 3 ∣ n - 1
          · rw [if_pos hd, if_pos (by omega : 3 ∣ n - 4)]
          · rw [if_neg hd, if_neg (by omega : ¬ 3 ∣ n - 4)]
        have hgB : Nat.gcd (n - 3) 3 = Nat.gcd n 3 := by
          rw [hgcd (n - 3), hgcd n]
          by_cases hd : 3 ∣ n - 3
          · rw [if_pos hd, if_pos (by omega : 3 ∣ n)]
          · rw [if_neg hd, if_neg (by omega : ¬ 3 ∣ n)]
        rw [hP, hQ, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega), hgA, hgB]
        ring
  simp only [P16745298110042966672.a, A109007,
    A109007.P2466095578235204701.a, A047375,
    A047375.P15012479228159849092.a, A047327,
    A047327.P5576792846900131779.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hmain n]
  ring
