import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*A008621(n)+n` -/
theorem A047307.P18243099052208314313.correct : A047307.P18243099052208314313.Spec := by
  have gd1 : ([1, -1, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have gd2 : ([1, -1, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have gd3 : ([1, -1, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have gd4 : ([1, -1, 0, 0, -1, 1] : List ℤ).getD 4 0 = -1 := by decide
  have gd5 : ([1, -1, 0, 0, -1, 1] : List ℤ).getD 5 0 = 1 := by decide
  have nd0 : ([1] : List ℤ).getD 0 0 = 1 := by decide
  have nd1 : ([1] : List ℤ).getD 1 0 = 0 := by decide
  have nd2 : ([1] : List ℤ).getD 2 0 = 0 := by decide
  have nd3 : ([1] : List ℤ).getD 3 0 = 0 := by decide
  have nd4 : ([1] : List ℤ).getD 4 0 = 0 := by decide
  have hlen : ([1, -1, 0, 0, -1, 1] : List ℤ).length = 6 := by decide
  have h0 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have h1 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, gd1, gd2, gd3, gd4, gd5, nd0, nd1, nd2, nd3, nd4]
  have h2 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, 1] 2 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, gd1, gd2, gd3, gd4, gd5, nd0, nd1, nd2, nd3, nd4]
  have h3 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, 1] 3 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, h2, gd1, gd2, gd3, gd4, gd5, nd0, nd1, nd2, nd3, nd4]
  have h4 : SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, 1] 4 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, gd1, gd2, gd3, gd4, gd5, nd0, nd1, nd2, nd3, nd4]
  have hdef : ∀ m, A008621 m = SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, 1] m := by
    intro m
    simp [A008621, A008621.P16254263843810723736.a]
  have r0 : A047307.P8705197779479072649.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    show SequenceMachineLib.rec ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 3
    rw [h]
    rfl
  have r1 : A047307.P8705197779479072649.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    show SequenceMachineLib.rec ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 4
    rw [h]
    rfl
  have r2 : A047307.P8705197779479072649.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    show SequenceMachineLib.rec ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 5
    rw [h]
    rfl
  have r3 : A047307.P8705197779479072649.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    show SequenceMachineLib.rec ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 6
    rw [h]
    rfl
  have r4 : A047307.P8705197779479072649.a 4 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    show SequenceMachineLib.rec ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 10
    rw [h]
    rfl
  have key : ∀ n, A047307.P8705197779479072649.a n = 3 * A008621 n + (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hdef, h0, h1, h2, h3, h4, r0, r1, r2, r3, r4]
      · have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hb : A008621 n = A008621 (n - 1) + A008621 (n - 4) - A008621 (n - 5) := by
          have h_eq := SequenceMachineLib.ogf_eq_lags [1] [1, -1, 0, 0, -1, 1] n (by show (1 : ℕ) ≤ n; omega) (by show (6 : ℕ) ≤ n + 1; omega)
          rw [hdef n, hdef (n - 1), hdef (n - 4), hdef (n - 5), h_eq]
          simp [hlen, Finset.sum_range_succ, gd1, gd2, gd3, gd4, gd5] <;> ring
        have hr : A047307.P8705197779479072649.a n = A047307.P8705197779479072649.a (n - 1) + A047307.P8705197779479072649.a (n - 4) - A047307.P8705197779479072649.a (n - 5) := by
          have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simp; omega)
          have hh1 : n - 1 < n := by omega
          have hh4 : n - 4 < n := by omega
          have hh5 : n - 5 < n := by omega
          simp [hh1, hh4, hh5] at h
          exact h
        have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        have c5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
        rw [hr, ih1, ih4, ih5, hb, c1, c4, c5]
        ring
  show ∀ n, P18243099052208314313.a n = A047307 (n + 1)
  intro n
  have hL : P18243099052208314313.a n = 3 * A008621 n + (n : ℤ) := by
    simp only [P18243099052208314313.a, SequenceMachineLib.memo_apply]
  have hR : A047307 (n + 1) = A047307.P8705197779479072649.a n := by
    simp only [A047307, Nat.add_sub_cancel]
  rw [hL, hR]
  exact (key n).symm
