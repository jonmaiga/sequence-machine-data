import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, a(n-5))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=3, a(5)=1` -/
theorem A047287.P9543729031458447099.correct : A047287.P9543729031458447099.Spec := by
  intro n
  have hfseed0 : P9543729031458447099.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 3, 1] : List ℕ)
      (fun n f1 => Nat.gcd 3 (f1 (n - 5)))
      (show (0 : ℕ) < ([0, 1, 1, 1, 3, 1] : List ℕ).length by decide)
    simpa [P9543729031458447099.f1] using h
  have hfseed1 : P9543729031458447099.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 3, 1] : List ℕ)
      (fun n f1 => Nat.gcd 3 (f1 (n - 5)))
      (show (1 : ℕ) < ([0, 1, 1, 1, 3, 1] : List ℕ).length by decide)
    simpa [P9543729031458447099.f1] using h
  have hfseed2 : P9543729031458447099.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 3, 1] : List ℕ)
      (fun n f1 => Nat.gcd 3 (f1 (n - 5)))
      (show (2 : ℕ) < ([0, 1, 1, 1, 3, 1] : List ℕ).length by decide)
    simpa [P9543729031458447099.f1] using h
  have hfseed3 : P9543729031458447099.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 3, 1] : List ℕ)
      (fun n f1 => Nat.gcd 3 (f1 (n - 5)))
      (show (3 : ℕ) < ([0, 1, 1, 1, 3, 1] : List ℕ).length by decide)
    simpa [P9543729031458447099.f1] using h
  have hfseed4 : P9543729031458447099.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 3, 1] : List ℕ)
      (fun n f1 => Nat.gcd 3 (f1 (n - 5)))
      (show (4 : ℕ) < ([0, 1, 1, 1, 3, 1] : List ℕ).length by decide)
    simpa [P9543729031458447099.f1] using h
  have hfseed5 : P9543729031458447099.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 3, 1] : List ℕ)
      (fun n f1 => Nat.gcd 3 (f1 (n - 5)))
      (show (5 : ℕ) < ([0, 1, 1, 1, 3, 1] : List ℕ).length by decide)
    simpa [P9543729031458447099.f1] using h
  have hbseed0 : P1044627375723699757.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
      (show (0 : ℕ) < ([0, 1, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [P1044627375723699757.a] using h
  have hbseed1 : P1044627375723699757.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
      (show (1 : ℕ) < ([0, 1, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [P1044627375723699757.a] using h
  have hbseed2 : P1044627375723699757.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
      (show (2 : ℕ) < ([0, 1, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [P1044627375723699757.a] using h
  have hbseed3 : P1044627375723699757.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
      (show (3 : ℕ) < ([0, 1, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [P1044627375723699757.a] using h
  have hbseed4 : P1044627375723699757.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
      (show (4 : ℕ) < ([0, 1, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [P1044627375723699757.a] using h
  have hbseed5 : P1044627375723699757.a 5 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
      (show (5 : ℕ) < ([0, 1, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [P1044627375723699757.a] using h
  have hf : ∀ k, P9543729031458447099.f1 k =
      if k = 0 then 0 else if k % 5 = 4 then 3 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk6 : k < 6
      · have hk5 : k ≤ 5 := by omega
        interval_cases k <;>
          simp [hfseed0, hfseed1, hfseed2, hfseed3, hfseed4, hfseed5]
      · have hk0 : k ≠ 0 := by omega
        have hk50 : k - 5 ≠ 0 := by omega
        have hlt : k - 5 < k := by omega
        have hstep : P9543729031458447099.f1 k =
            Nat.gcd 3 (P9543729031458447099.f1 (k - 5)) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 1, 3, 1] : List ℕ)
            (fun n f1 => Nat.gcd 3 (f1 (n - 5)))
            (show ([0, 1, 1, 1, 3, 1] : List ℕ).length ≤ k by
              simp only [List.length_cons, List.length_nil]; omega)
          simpa [hlt, P9543729031458447099.f1] using h
        have hih := ih (k - 5) hlt
        by_cases h4 : k % 5 = 4
        · have h45 : (k - 5) % 5 = 4 := by omega
          rw [hstep, hih, if_neg hk50, if_pos h45, if_neg hk0, if_pos h4]
          decide
        · have h45 : ¬ (k - 5) % 5 = 4 := by omega
          rw [hstep, hih, if_neg hk50, if_neg h45, if_neg hk0, if_neg h4]
          decide
  have hBdiff : ∀ m, 1 ≤ m →
      P1044627375723699757.a m - P1044627375723699757.a (m - 1) =
        (P9543729031458447099.f1 m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1
      by_cases hm6 : m < 6
      · have hm5 : m ≤ 5 := by omega
        interval_cases m <;>
          norm_num [hbseed0, hbseed1, hbseed2, hbseed3, hbseed4, hbseed5,
            hfseed1, hfseed2, hfseed3, hfseed4, hfseed5]
      · have hlt1 : m - 1 < m := by omega
        have hlt5 : m - 5 < m := by omega
        have hlt6 : m - 6 < m := by omega
        have hstepB : P1044627375723699757.a m =
            P1044627375723699757.a (m - 1) + P1044627375723699757.a (m - 5) -
              P1044627375723699757.a (m - 6) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
            (show ([0, 1, 2, 3, 6, 7] : List ℤ).length ≤ m by
              simp only [List.length_cons, List.length_nil]; omega)
          simpa [hlt1, hlt5, hlt6, P1044627375723699757.a] using h
        have ih' := ih (m - 5) (by omega) (by omega)
        have hsub : m - 5 - 1 = m - 6 := by omega
        rw [hsub] at ih'
        have hfeq : P9543729031458447099.f1 m =
            P9543729031458447099.f1 (m - 5) := by
          have hmod : m % 5 = (m - 5) % 5 := by omega
          rw [hf m, hf (m - 5), if_neg (show m ≠ 0 by omega),
            if_neg (show m - 5 ≠ 0 by omega), hmod]
        rw [← hfeq] at ih'
        rw [hstepB]
        linarith [ih']
  have haB : ∀ k, (P9543729031458447099.a k : ℤ) =
      P1044627375723699757.a k := by
    intro k
    induction k with
    | zero =>
      simp [P9543729031458447099.a, hfseed0, hbseed0]
    | succ k ihk =>
      have hsum : P9543729031458447099.a (k + 1) =
          P9543729031458447099.a k + P9543729031458447099.f1 (k + 1) := by
        simp [P9543729031458447099.a, Finset.sum_range_succ]
      have hdiff : P1044627375723699757.a (k + 1) -
          P1044627375723699757.a k =
            (P9543729031458447099.f1 (k + 1) : ℤ) := by
        have h := hBdiff (k + 1) (by omega)
        simpa using h
      rw [hsum]
      push_cast
      linarith [ihk, hdiff]
  simpa [A047287] using haB n
