import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=3, a(5)=1` -/
theorem A047287.P13550701220164712579.correct : A047287.P13550701220164712579.Spec := by
  have h_f0 : P13550701220164712579.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by simp)
    simpa [P13550701220164712579.f1] using h
  have h_f1 : P13550701220164712579.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by simp)
    simpa [P13550701220164712579.f1] using h
  have h_f2 : P13550701220164712579.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by simp)
    simpa [P13550701220164712579.f1] using h
  have h_f3 : P13550701220164712579.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by simp)
    simpa [P13550701220164712579.f1] using h
  have h_f4 : P13550701220164712579.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by simp)
    simpa [P13550701220164712579.f1] using h
  have h_f5 : P13550701220164712579.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by simp)
    simpa [P13550701220164712579.f1] using h
  have h_b0 : P1044627375723699757.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by simp)
    simpa [P1044627375723699757.a] using h
  have h_b1 : P1044627375723699757.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by simp)
    simpa [P1044627375723699757.a] using h
  have h_b2 : P1044627375723699757.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by simp)
    simpa [P1044627375723699757.a] using h
  have h_b3 : P1044627375723699757.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by simp)
    simpa [P1044627375723699757.a] using h
  have h_b4 : P1044627375723699757.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by simp)
    simpa [P1044627375723699757.a] using h
  have h_b5 : P1044627375723699757.a 5 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 3, 6, 7]
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by simp)
    simpa [P1044627375723699757.a] using h
  have hform : ∀ k : ℕ, P13550701220164712579.f1 k =
      (if k = 0 then 0 else if k % 5 = 4 then 3 else 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk6 : k < 6
      · clear IH
        interval_cases k <;> simp [h_f0, h_f1, h_f2, h_f3, h_f4, h_f5]
      · have hk : 6 ≤ k := by omega
        have hrec : P13550701220164712579.f1 k =
            P13550701220164712579.f1 (k - 5) ^ P13550701220164712579.f1 (k - 1) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 1, 3, 1]
            (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := k) (by simpa using hk)
          have hlt5 : k - 5 < k := by omega
          have hlt1 : k - 1 < k := by omega
          simpa [P13550701220164712579.f1, hlt5, hlt1] using h
        have hk0 : k ≠ 0 := by omega
        have hk5ne : k - 5 ≠ 0 := by omega
        have hk1ne : k - 1 ≠ 0 := by omega
        rw [hrec, IH (k - 5) (by omega), IH (k - 1) (by omega)]
        by_cases h4 : k % 5 = 4
        · have e5 : (k - 5) % 5 = 4 := by omega
          have e1 : (k - 1) % 5 ≠ 4 := by omega
          simp [hk0, hk5ne, hk1ne, h4, e5, e1]
        · have e5 : (k - 5) % 5 ≠ 4 := by omega
          simp [hk0, hk5ne, hk1ne, h4, e5]
  have hfperiod : ∀ n : ℕ, 6 ≤ n → P13550701220164712579.f1 n =
      P13550701220164712579.f1 (n - 5) := by
    intro n hn
    rw [hform n, hform (n - 5)]
    have hm : ((n - 5) % 5 = 4) ↔ (n % 5 = 4) := by omega
    have hn0 : n ≠ 0 := by omega
    have hn5 : n - 5 ≠ 0 := by omega
    simp [hn0, hn5, hm]
  have key : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1),
      P13550701220164712579.f1 j : ℕ) : ℤ) = P1044627375723699757.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn6 : n < 6
      · clear IH
        interval_cases n <;>
          norm_num [Finset.sum_range_succ, h_f0, h_f1, h_f2, h_f3, h_f4, h_f5,
            h_b0, h_b1, h_b2, h_b3, h_b4, h_b5]
      · have hn : 6 ≤ n := by omega
        have hb_rec : P1044627375723699757.a n = P1044627375723699757.a (n - 1) +
            P1044627375723699757.a (n - 5) - P1044627375723699757.a (n - 6) := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 2, 3, 6, 7]
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := n) (by simpa using hn)
          have hlt1 : n - 1 < n := by omega
          have hlt5 : n - 5 < n := by omega
          have hlt6 : n - 6 < n := by omega
          simpa [P1044627375723699757.a, hlt1, hlt5, hlt6] using h
        have hSn : (∑ j ∈ Finset.range (n + 1), P13550701220164712579.f1 j) =
            (∑ j ∈ Finset.range (n - 1 + 1), P13550701220164712579.f1 j) +
              P13550701220164712579.f1 n := by
          rw [show n + 1 = (n - 1 + 1) + 1 by omega, Finset.sum_range_succ,
            show n - 1 + 1 = n by omega]
        have hS5 : (∑ j ∈ Finset.range (n - 5 + 1), P13550701220164712579.f1 j) =
            (∑ j ∈ Finset.range (n - 6 + 1), P13550701220164712579.f1 j) +
              P13550701220164712579.f1 (n - 5) := by
          rw [show n - 5 + 1 = (n - 6 + 1) + 1 by omega, Finset.sum_range_succ,
            show n - 6 + 1 = n - 5 by omega]
        have e_n : ((∑ j ∈ Finset.range (n + 1),
            P13550701220164712579.f1 j : ℕ) : ℤ) =
            P1044627375723699757.a (n - 1) + (P13550701220164712579.f1 n : ℤ) := by
          rw [hSn, Nat.cast_add, IH (n - 1) (by omega)]
        have e_5 : P1044627375723699757.a (n - 5) = P1044627375723699757.a (n - 6) +
            (P13550701220164712579.f1 (n - 5) : ℤ) := by
          have h := IH (n - 5) (by omega)
          rw [hS5, Nat.cast_add, IH (n - 6) (by omega)] at h
          exact h.symm
        have ef : (P13550701220164712579.f1 n : ℤ) =
            (P13550701220164712579.f1 (n - 5) : ℤ) := by
          exact_mod_cast hfperiod n hn
        rw [hb_rec, e_n]
        linarith
  intro n
  simpa [A047287.P13550701220164712579.a, A047287] using key n
