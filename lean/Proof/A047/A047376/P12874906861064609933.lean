import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%n]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047376.P12874906861064609933.correct : A047376.P12874906861064609933.Spec := by
  intro n
  have hf0 : P12874906861064609933.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 0) (by norm_num)
    simpa [P12874906861064609933.f1] using h
  have hf1 : P12874906861064609933.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 1) (by norm_num)
    simpa [P12874906861064609933.f1] using h
  have hf2 : P12874906861064609933.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 2) (by norm_num)
    simpa [P12874906861064609933.f1] using h
  have hf3 : P12874906861064609933.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 3) (by norm_num)
    simpa [P12874906861064609933.f1] using h
  have hb0 : A047376.P16363263419380333710.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047376.P16363263419380333710.a] using h
  have hb1 : A047376.P16363263419380333710.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047376.P16363263419380333710.a] using h
  have hb2 : A047376.P16363263419380333710.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047376.P16363263419380333710.a] using h
  have hb3 : A047376.P16363263419380333710.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047376.P16363263419380333710.a] using h
  have hf_step : ∀ n, 4 ≤ n →
      P12874906861064609933.f1 n = P12874906861064609933.f1 (n - 3) % n := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := n) (by simpa using hn)
    simpa [P12874906861064609933.f1, hlt] using h
  have hb_step : ∀ n, 4 ≤ n →
      A047376.P16363263419380333710.a n =
        A047376.P16363263419380333710.a (n - 1) +
        A047376.P16363263419380333710.a (n - 3) -
        A047376.P16363263419380333710.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n)
      (by simpa using hn)
    simpa [A047376.P16363263419380333710.a, h1, h2, h3] using h
  have hf_bound : ∀ n, P12874906861064609933.f1 n ≤ 3 := by
    intro n
    refine Nat.strong_induction_on n (fun n ih => ?_)
    by_cases hn : n < 4
    · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
    · have hn4 : 4 ≤ n := by omega
      rw [hf_step n hn4]
      have hle := ih (n - 3) (by omega)
      have hmod := Nat.mod_le (P12874906861064609933.f1 (n - 3)) n
      omega
  have hf_period : ∀ n, 4 ≤ n →
      P12874906861064609933.f1 n = P12874906861064609933.f1 (n - 3) := by
    intro n hn
    rw [hf_step n hn]
    apply Nat.mod_eq_of_lt
    have hle := hf_bound (n - 3)
    omega
  have hS : ∀ m, P12874906861064609933.a (m + 1) =
      P12874906861064609933.a m + P12874906861064609933.f1 (m + 1) := by
    intro m
    simp only [P12874906861064609933.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hS0 : P12874906861064609933.a 0 = 1 := by
    simp [P12874906861064609933.a, hf0]
  have hS1 : P12874906861064609933.a 1 = 4 := by
    have h := hS 0
    rw [hS0, hf1] at h
    exact h
  have hS2 : P12874906861064609933.a 2 = 5 := by
    have h := hS 1
    rw [hS1, hf2] at h
    exact h
  have hS3 : P12874906861064609933.a 3 = 8 := by
    have h := hS 2
    rw [hS2, hf3] at h
    exact h
  have hmain : ∀ n, (P12874906861064609933.a n : ℤ) =
      A047376.P16363263419380333710.a n := by
    intro n
    refine Nat.strong_induction_on n (fun n ih => ?_)
    by_cases hn : n < 4
    · interval_cases n <;>
        simp [hS0, hS1, hS2, hS3, hb0, hb1, hb2, hb3]
    · have hn4 : 4 ≤ n := by omega
      have hrel_n : P12874906861064609933.a n =
          P12874906861064609933.a (n - 1) + P12874906861064609933.f1 n := by
        have h := hS (n - 1)
        have e : n - 1 + 1 = n := by omega
        rw [e] at h
        exact h
      have hrel_3 : P12874906861064609933.a (n - 3) =
          P12874906861064609933.a (n - 4) +
          P12874906861064609933.f1 (n - 3) := by
        have h := hS (n - 4)
        have e : n - 4 + 1 = n - 3 := by omega
        rw [e] at h
        exact h
      have hcastn : (P12874906861064609933.a n : ℤ) =
          (P12874906861064609933.a (n - 1) : ℤ) +
          (P12874906861064609933.f1 n : ℤ) := by
        exact_mod_cast hrel_n
      have hcast3 : (P12874906861064609933.a (n - 3) : ℤ) =
          (P12874906861064609933.a (n - 4) : ℤ) +
          (P12874906861064609933.f1 (n - 3) : ℤ) := by
        exact_mod_cast hrel_3
      have hf_int : (P12874906861064609933.f1 n : ℤ) =
          (P12874906861064609933.f1 (n - 3) : ℤ) := by
        rw [hf_period n hn4]
      linarith [ih (n - 1) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega), hcastn, hcast3, hf_int, hb_step n hn4]
  have hn_main := hmain n
  simpa [A047376] using hn_main
