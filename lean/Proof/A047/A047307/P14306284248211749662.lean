import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-4))²]` with `a(0)=3, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047307.P14306284248211749662.correct : A047307.P14306284248211749662.Spec := by
  intro n
  have hf0 : P14306284248211749662.f1 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 0) (by norm_num)
    simpa [P14306284248211749662.f1] using h
  have hf1 : P14306284248211749662.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 1) (by norm_num)
    simpa [P14306284248211749662.f1] using h
  have hf2 : P14306284248211749662.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 2) (by norm_num)
    simpa [P14306284248211749662.f1] using h
  have hf3 : P14306284248211749662.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 3) (by norm_num)
    simpa [P14306284248211749662.f1] using h
  have hf4 : P14306284248211749662.f1 4 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 4) (by norm_num)
    simpa [P14306284248211749662.f1] using h
  have hb0 : P8705197779479072649.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by norm_num)
    simpa [P8705197779479072649.a] using h
  have hb1 : P8705197779479072649.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by norm_num)
    simpa [P8705197779479072649.a] using h
  have hb2 : P8705197779479072649.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by norm_num)
    simpa [P8705197779479072649.a] using h
  have hb3 : P8705197779479072649.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by norm_num)
    simpa [P8705197779479072649.a] using h
  have hb4 : P8705197779479072649.a 4 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by norm_num)
    simpa [P8705197779479072649.a] using h
  have hf_step : ∀ m, 5 ≤ m →
      P14306284248211749662.f1 m = (2 - P14306284248211749662.f1 (m - 4)) ^ 2 := by
    intro m hm
    have hlt : m - 4 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([3, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := m) (by show 5 ≤ m; exact hm)
    simpa [P14306284248211749662.f1, hlt] using h
  have hb_step : ∀ m, 5 ≤ m →
      P8705197779479072649.a m = P8705197779479072649.a (m - 1) +
        P8705197779479072649.a (m - 4) - P8705197779479072649.a (m - 5) := by
    intro m hm
    have hlt1 : m - 1 < m := by omega
    have hlt4 : m - 4 < m := by omega
    have hlt5 : m - 5 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) (by show 5 ≤ m; exact hm)
    simpa [P8705197779479072649.a, hlt1, hlt4, hlt5] using h
  have hf14 : ∀ k, 1 ≤ k →
      P14306284248211749662.f1 k = 1 ∨ P14306284248211749662.f1 k = 4 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih hk
    by_cases hk5 : k < 5
    · have hkcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hkcases with rfl | rfl | rfl | rfl <;> simp [hf1, hf2, hf3, hf4]
    · have hm5 : 5 ≤ k := by omega
      rw [hf_step k hm5]
      have hlt : k - 4 < k := by omega
      have hk4 : 1 ≤ k - 4 := by omega
      rcases ih (k - 4) hlt hk4 with h | h
      · rw [h]; left; norm_num
      · rw [h]; right; norm_num
  have hf_sq : ∀ k, 1 ≤ k →
      (2 - P14306284248211749662.f1 k) ^ 2 = P14306284248211749662.f1 k := by
    intro k hk
    rcases hf14 k hk with h | h <;> rw [h] <;> norm_num
  have hSsucc : ∀ m, 1 ≤ m →
      (∑ j ∈ Finset.range (m + 1), P14306284248211749662.f1 j) =
        (∑ j ∈ Finset.range ((m - 1) + 1), P14306284248211749662.f1 j) +
          P14306284248211749662.f1 m := by
    intro m hm
    have hm_eq : (m - 1) + 1 = m := by omega
    rw [hm_eq, Finset.sum_range_succ]
  have hmain : ∀ m, (∑ j ∈ Finset.range (m + 1), P14306284248211749662.f1 j) =
      P8705197779479072649.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm5 : m < 5
    · have hmcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hmcases with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
    · have hm5' : 5 ≤ m := by omega
      have hf_eq : P14306284248211749662.f1 m =
          P8705197779479072649.a (m - 4) - P8705197779479072649.a (m - 5) := by
        have hstep : P14306284248211749662.f1 m = P14306284248211749662.f1 (m - 4) := by
          rw [hf_step m hm5']
          exact hf_sq (m - 4) (by omega)
        have hdiff : P14306284248211749662.f1 (m - 4) =
            (∑ j ∈ Finset.range ((m - 4) + 1), P14306284248211749662.f1 j) -
              (∑ j ∈ Finset.range ((m - 5) + 1), P14306284248211749662.f1 j) := by
          have h := hSsucc (m - 4) (by omega)
          have hm_eq : (m - 4) - 1 = m - 5 := by omega
          rw [hm_eq] at h
          linarith
        have hih4 := ih (m - 4) (by omega)
        have hih5 := ih (m - 5) (by omega)
        linarith
      have hSn := hSsucc m (by omega)
      have hih1 := ih (m - 1) (by omega)
      have hb := hb_step m hm5'
      linarith
  simpa [P14306284248211749662.a, A047307] using hmain n
