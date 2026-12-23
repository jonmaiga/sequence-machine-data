import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(A184549(n)/4)` -/
theorem A047324.P8101454784787405956.correct : A047324.P8101454784787405956.Spec := by
  have rA0 : SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 0 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rA1 : SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 6 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rA2 : SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 17 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rA3 : SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 23 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rA4 : SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 28 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rB0 : SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 0 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rB1 : SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 2 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rB2 : SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 5 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rB3 : SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 6 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have rB4 : SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 7 := SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hrecA : ∀ m, 5 ≤ m → SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) m = SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 1) + SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 4) - SequenceMachineLib.rec ([0, 6, 17, 23, 28] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 5) := by
    intro m hm
    have hm' : ([0, 6, 17, 23, 28] : List ℤ).length ≤ m := by simpa using hm
    have hm1 : m - 1 < m := by omega
    have hm4 : m - 4 < m := by omega
    have hm5 : m - 5 < m := by omega
    rw [SequenceMachineLib.rec_of_le _ _ hm']
    simp [hm1, hm4, hm5]
  have hrecB : ∀ m, 5 ≤ m → SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) m = SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 1) + SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 4) - SequenceMachineLib.rec ([0, 2, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 5) := by
    intro m hm
    have hm' : ([0, 2, 5, 6, 7] : List ℤ).length ≤ m := by simpa using hm
    have hm1 : m - 1 < m := by omega
    have hm4 : m - 4 < m := by omega
    have hm5 : m - 5 < m := by omega
    rw [SequenceMachineLib.rec_of_le _ _ hm']
    simp [hm1, hm4, hm5]
  have hArec : ∀ m, 5 ≤ m → A184549 m = A184549 (m - 1) + A184549 (m - 4) - A184549 (m - 5) := hrecA
  have hBrec : ∀ m, 5 ≤ m → A047324.P9945342899433440755.a m = A047324.P9945342899433440755.a (m - 1) + A047324.P9945342899433440755.a (m - 4) - A047324.P9945342899433440755.a (m - 5) := hrecB
  have hA0 : A184549 0 = 0 := rA0
  have hA1 : A184549 1 = 6 := rA1
  have hA2 : A184549 2 = 17 := rA2
  have hA3 : A184549 3 = 23 := rA3
  have hA4 : A184549 4 = 28 := rA4
  have hB0 : A047324.P9945342899433440755.a 0 = 0 := rB0
  have hB1 : A047324.P9945342899433440755.a 1 = 2 := rB1
  have hB2 : A047324.P9945342899433440755.a 2 = 5 := rB2
  have hB3 : A047324.P9945342899433440755.a 3 = 6 := rB3
  have hB4 : A047324.P9945342899433440755.a 4 = 7 := rB4
  have key : ∀ n, 4 * A047324.P9945342899433440755.a n - A184549 n = (if n % 4 = 0 then (0 : ℤ) else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hA0, hA1, hA2, hA3, hA4, hB0, hB1, hB2, hB3, hB4]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        rw [show (n - 1) % 4 = (n - 5) % 4 by omega] at ih1
        rw [show (n - 4) % 4 = n % 4 by omega] at ih4
        rw [hArec n hn5, hBrec n hn5]
        linarith [ih1, ih4, ih5]
  intro n
  have hd := key n
  have hd0 : (0 : ℤ) ≤ 4 * A047324.P9945342899433440755.a n - A184549 n := by
    rw [hd]
    split_ifs <;> norm_num
  have hd4 : 4 * A047324.P9945342899433440755.a n - A184549 n < 4 := by
    rw [hd]
    split_ifs <;> norm_num
  show ⌈(A184549 n : ℚ) / 4⌉ = A047324.P9945342899433440755.a n
  rw [Int.ceil_eq_iff]
  constructor
  · have h4q : ((4 * A047324.P9945342899433440755.a n - A184549 n : ℤ) : ℚ) < 4 := by exact_mod_cast hd4
    push_cast at h4q
    linarith
  · have h0q : (0 : ℚ) ≤ ((4 * A047324.P9945342899433440755.a n - A184549 n : ℤ) : ℚ) := by exact_mod_cast hd0
    push_cast at h0q
    linarith
