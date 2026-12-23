import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[ogf((x+2x^2)/(1+x+x^2+x^3))]]+n` -/
theorem A047324.P1753501744989316097.correct : A047324.P1753501744989316097.Spec := by
  intro n
  have hg0 : SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hg1 : SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] 1 = 1 := by
    have h1 := SequenceMachineLib.ogf_apply [0, 1, 2] [1, 1, 1, 1] 1
    rw [Finset.sum_range_one, hg0] at h1
    have hn1 : ([0, 1, 2] : List ℤ).getD 1 0 = 1 := rfl
    have hd1 : ([1, 1, 1, 1] : List ℤ).getD (1 - 0) 0 = 1 := rfl
    rw [hn1, hd1] at h1
    rw [h1]
    norm_num
  have hg2 : SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] 2 = 1 := by
    have h2 := SequenceMachineLib.ogf_apply [0, 1, 2] [1, 1, 1, 1] 2
    have hn2 : ([0, 1, 2] : List ℤ).getD 2 0 = 2 := rfl
    have hd20 : ([1, 1, 1, 1] : List ℤ).getD (2 - 0) 0 = 1 := rfl
    have hd21 : ([1, 1, 1, 1] : List ℤ).getD (2 - 1) 0 = 1 := rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hn2, hd20, hd21, hg0, hg1, zero_add] at h2
    rw [h2]
    norm_num
  have hg3 : SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] 3 = -2 := by
    have h3 := SequenceMachineLib.ogf_apply [0, 1, 2] [1, 1, 1, 1] 3
    have hn3 : ([0, 1, 2] : List ℤ).getD 3 0 = 0 := rfl
    have hd30 : ([1, 1, 1, 1] : List ℤ).getD (3 - 0) 0 = 1 := rfl
    have hd31 : ([1, 1, 1, 1] : List ℤ).getD (3 - 1) 0 = 1 := rfl
    have hd32 : ([1, 1, 1, 1] : List ℤ).getD (3 - 2) 0 = 1 := rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hn3, hd30, hd31, hd32, hg0, hg1, hg2, zero_add] at h3
    rw [h3]
    norm_num
  have hf_lag : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] n = -SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (n - 1) - SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (n - 2) - SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (n - 3) := by
    intro n hn
    have hlag := SequenceMachineLib.ogf_eq_lags [0, 1, 2] [1, 1, 1, 1] n (by show 3 ≤ n; omega) (by show 4 ≤ n + 1; omega)
    have hlen : ([1, 1, 1, 1] : List ℤ).length - 1 = 3 := rfl
    have hd1 : ([1, 1, 1, 1] : List ℤ).getD (0 + 1) 0 = 1 := rfl
    have hd2 : ([1, 1, 1, 1] : List ℤ).getD (1 + 1) 0 = 1 := rfl
    have hd3 : ([1, 1, 1, 1] : List ℤ).getD (2 + 1) 0 = 1 := rfl
    have hsum : (∑ j ∈ Finset.range (([1, 1, 1, 1] : List ℤ).length - 1), ([1, 1, 1, 1] : List ℤ).getD (j + 1) 0 * SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (n - (j + 1))) = 1 * SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (n - (0 + 1)) + 1 * SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (n - (1 + 1)) + 1 * SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (n - (2 + 1)) := by
      simp only [hlen, Finset.sum_range_succ, Finset.sum_range_zero, hd1, hd2, hd3, zero_add]
    rw [hlag, hsum]
    have e1 : n - (0 + 1) = n - 1 := by omega
    have e2 : n - (1 + 1) = n - 2 := by omega
    have e3 : n - (2 + 1) = n - 3 := by omega
    simp only [e1, e2, e3]
    ring
  have hf2per : ∀ k, SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] (k + 4) = SequenceMachineLib.ogf [0, 1, 2] [1, 1, 1, 1] k := by
    intro k
    have h1 := hf_lag (k + 4) (by omega)
    have h2 := hf_lag (k + 3) (by omega)
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 2 = k + 2 := by omega
    have e3 : k + 4 - 3 = k + 1 := by omega
    have e4 : k + 3 - 1 = k + 2 := by omega
    have e5 : k + 3 - 2 = k + 1 := by omega
    have e6 : k + 3 - 3 = k := by omega
    simp only [e1, e2, e3, e4, e5, e6] at h1 h2
    rw [h1, h2]
    ring
  have hf2perF : ∀ k, P1753501744989316097.f2 (k + 4) = P1753501744989316097.f2 k := hf2per
  have hf20 : P1753501744989316097.f2 0 = 0 := hg0
  have hf21 : P1753501744989316097.f2 1 = 1 := hg1
  have hf22 : P1753501744989316097.f2 2 = 1 := hg2
  have hf23 : P1753501744989316097.f2 3 = -2 := hg3
  have hf21' : P1753501744989316097.f2 (0 + 1) = 1 := hf21
  have hf22' : P1753501744989316097.f2 (1 + 1) = 1 := hf22
  have hf23' : P1753501744989316097.f2 (2 + 1) = -2 := hf23
  have hf24 : P1753501744989316097.f2 4 = 0 := by
    have h := hf2perF 0
    rw [hf20] at h
    exact h
  have hf24' : P1753501744989316097.f2 (3 + 1) = 0 := hf24
  have hf1_succ : ∀ n, P1753501744989316097.f1 (n + 1) = P1753501744989316097.f1 n + P1753501744989316097.f2 (n + 1) := by
    intro n
    show (∑ j ∈ Finset.range (n + 1 + 1), P1753501744989316097.f2 j) = (∑ j ∈ Finset.range (n + 1), P1753501744989316097.f2 j) + P1753501744989316097.f2 (n + 1)
    rw [Finset.sum_range_succ]
  have hf10 : P1753501744989316097.f1 0 = 0 := by
    show (∑ j ∈ Finset.range (0 + 1), P1753501744989316097.f2 j) = 0
    rw [Finset.sum_range_one, hf20]
  have hf11 : P1753501744989316097.f1 1 = 1 := by
    show P1753501744989316097.f1 (0 + 1) = 1
    rw [hf1_succ 0, hf10, hf21']
    norm_num
  have hf12 : P1753501744989316097.f1 2 = 2 := by
    show P1753501744989316097.f1 (1 + 1) = 2
    rw [hf1_succ 1, hf11, hf22']
    norm_num
  have hf13 : P1753501744989316097.f1 3 = 0 := by
    show P1753501744989316097.f1 (2 + 1) = 0
    rw [hf1_succ 2, hf12, hf23']
    norm_num
  have hf14 : P1753501744989316097.f1 4 = 0 := by
    show P1753501744989316097.f1 (3 + 1) = 0
    rw [hf1_succ 3, hf13, hf24']
    norm_num
  have hf11' : P1753501744989316097.f1 (0 + 1) = 1 := hf11
  have hf12' : P1753501744989316097.f1 (1 + 1) = 2 := hf12
  have hf13' : P1753501744989316097.f1 (2 + 1) = 0 := hf13
  have hf14' : P1753501744989316097.f1 (3 + 1) = 0 := hf14
  have hf1per : ∀ k, P1753501744989316097.f1 (k + 4) = P1753501744989316097.f1 k := by
    intro k
    induction k with
    | zero =>
      show P1753501744989316097.f1 4 = P1753501744989316097.f1 0
      rw [hf14, hf10]
    | succ k ihk =>
      show P1753501744989316097.f1 (k + 1 + 4) = P1753501744989316097.f1 (k + 1)
      have htop : P1753501744989316097.f1 (k + 1 + 4) = P1753501744989316097.f1 (k + 4) + P1753501744989316097.f2 (k + 4 + 1) := hf1_succ (k + 4)
      have hbot : P1753501744989316097.f1 (k + 1) = P1753501744989316097.f1 k + P1753501744989316097.f2 (k + 1) := hf1_succ k
      have hper : P1753501744989316097.f2 (k + 4 + 1) = P1753501744989316097.f2 (k + 1) := hf2perF (k + 1)
      rw [htop, ihk, hbot, hper]
  have ha_succ : ∀ n, P1753501744989316097.a (n + 1) = P1753501744989316097.a n + (P1753501744989316097.f1 (n + 1) + 1) := by
    intro n
    show (∑ j ∈ Finset.range (n + 1 + 1), P1753501744989316097.f1 j) + ((n + 1 : ℕ) : ℤ) = ((∑ j ∈ Finset.range (n + 1), P1753501744989316097.f1 j) + (n : ℤ)) + (P1753501744989316097.f1 (n + 1) + 1)
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P1753501744989316097.a 0 = 0 := by
    show (∑ j ∈ Finset.range (0 + 1), P1753501744989316097.f1 j) + ((0 : ℕ) : ℤ) = 0
    rw [Finset.sum_range_one, hf10]
    norm_num
  have ha1 : P1753501744989316097.a 1 = 2 := by
    show P1753501744989316097.a (0 + 1) = 2
    rw [ha_succ 0, ha0, hf11']
    norm_num
  have ha2 : P1753501744989316097.a 2 = 5 := by
    show P1753501744989316097.a (1 + 1) = 5
    rw [ha_succ 1, ha1, hf12']
    norm_num
  have ha3 : P1753501744989316097.a 3 = 6 := by
    show P1753501744989316097.a (2 + 1) = 6
    rw [ha_succ 2, ha2, hf13']
    norm_num
  have ha4 : P1753501744989316097.a 4 = 7 := by
    show P1753501744989316097.a (3 + 1) = 7
    rw [ha_succ 3, ha3, hf14']
    norm_num
  have ha_rec : ∀ m, P1753501744989316097.a (m + 5) = P1753501744989316097.a (m + 4) + P1753501744989316097.a (m + 1) - P1753501744989316097.a m := by
    intro m
    have e5a : P1753501744989316097.a (m + 5) = P1753501744989316097.a (m + 4) + (P1753501744989316097.f1 (m + 5) + 1) := ha_succ (m + 4)
    have e5b : P1753501744989316097.f1 (m + 5) = P1753501744989316097.f1 (m + 1) := hf1per (m + 1)
    rw [e5a, e5b, ha_succ m]
    ring
  have hb0 : A047324.P9945342899433440755.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 0
    rw [SequenceMachineLib.rec_of_lt [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (0 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)]
    decide
  have hb1 : A047324.P9945342899433440755.a 1 = 2 := by
    show SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 2
    rw [SequenceMachineLib.rec_of_lt [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (1 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)]
    decide
  have hb2 : A047324.P9945342899433440755.a 2 = 5 := by
    show SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (2 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)]
    decide
  have hb3 : A047324.P9945342899433440755.a 3 = 6 := by
    show SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 6
    rw [SequenceMachineLib.rec_of_lt [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (3 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)]
    decide
  have hb4 : A047324.P9945342899433440755.a 4 = 7 := by
    show SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 7
    rw [SequenceMachineLib.rec_of_lt [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (4 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)]
    decide
  have hbrec : ∀ n, 5 ≤ n → A047324.P9945342899433440755.a n = A047324.P9945342899433440755.a (n - 1) + A047324.P9945342899433440755.a (n - 4) - A047324.P9945342899433440755.a (n - 5) := by
    intro n hn
    show SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n = SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n - 1) + SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n - 4) - SequenceMachineLib.rec [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n - 5)
    have h := SequenceMachineLib.rec_of_le [0, 2, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show ([0, 2, 5, 6, 7] : List ℤ).length ≤ n from hn)
    have i1 : n - 1 < n := by omega
    have i4 : n - 4 < n := by omega
    have i5 : n - 5 < n := by omega
    dsimp only at h
    rw [if_pos i1, if_pos i4, if_pos i5] at h
    exact h
  have key : ∀ n, P1753501744989316097.a n = A047324.P9945342899433440755.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn5 : 5 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have ih4 := ih (m + 4) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hbrecm := hbrec (m + 5) (by omega)
      have e1 : m + 5 - 1 = m + 4 := by omega
      have e2 : m + 5 - 4 = m + 1 := by omega
      have e3 : m + 5 - 5 = m := by omega
      rw [e1, e2, e3] at hbrecm
      rw [ha_rec m, hbrecm, ih4, ih1, ih0]
    · have hlt : n < 5 := by omega
      interval_cases n <;> simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  show P1753501744989316097.a n = A047324.P9945342899433440755.a n
  exact key n
