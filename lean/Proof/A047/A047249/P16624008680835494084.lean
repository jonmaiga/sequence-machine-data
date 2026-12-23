import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-3))²]` with `a(0)=3, a(1)=1, a(2)=1, a(3)=4` -/
theorem A047249.P16624008680835494084.correct : A047249.P16624008680835494084.Spec := by
  intro n
  have hf0 : P16624008680835494084.f1 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 0) (by norm_num)
    simpa [P16624008680835494084.f1] using h
  have hf1 : P16624008680835494084.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 1) (by norm_num)
    simpa [P16624008680835494084.f1] using h
  have hf2 : P16624008680835494084.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 2) (by norm_num)
    simpa [P16624008680835494084.f1] using h
  have hf3 : P16624008680835494084.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 3) (by norm_num)
    simpa [P16624008680835494084.f1] using h
  have hb0 : P13199548698468958868.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P13199548698468958868.a] using h
  have hb1 : P13199548698468958868.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P13199548698468958868.a] using h
  have hb2 : P13199548698468958868.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P13199548698468958868.a] using h
  have hb3 : P13199548698468958868.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P13199548698468958868.a] using h
  have hf_rec : ∀ n, 4 ≤ n →
      P16624008680835494084.f1 n = (2 - P16624008680835494084.f1 (n - 3)) ^ 2 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([3, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := n) (by simp; omega)
    have hlt : n - 3 < n := by omega
    simpa [P16624008680835494084.f1, hlt] using h
  have hb_rec : ∀ n, 4 ≤ n →
      P13199548698468958868.a n =
        P13199548698468958868.a (n - 1) + P13199548698468958868.a (n - 3) -
          P13199548698468958868.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simp; omega)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [P13199548698468958868.a, h1, h3, h4] using h
  have hf_formula : ∀ n, 1 ≤ n →
      P16624008680835494084.f1 n = if n % 3 = 0 then (4 : ℤ) else 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih hn
    by_cases hlt4 : n < 4
    · interval_cases n <;> simp [hf1, hf2, hf3]
    · have hn4 : 4 ≤ n := by omega
      have hmod : (n - 3) % 3 = n % 3 := by omega
      have ih' := ih (n - 3) (by omega) (by omega)
      rw [hf_rec n hn4, ih']
      by_cases h0 : n % 3 = 0
      · have h0' : (n - 3) % 3 = 0 := by
          rw [hmod]; exact h0
        norm_num [h0, h0']
      · have h0' : ¬ (n - 3) % 3 = 0 := by
          rw [hmod]; exact h0
        norm_num [h0, h0']
  have hf_period : ∀ n, 4 ≤ n →
      P16624008680835494084.f1 n = P16624008680835494084.f1 (n - 3) := by
    intro n hn
    have h1 := hf_formula n (by omega)
    have h2 := hf_formula (n - 3) (by omega)
    have hmod : (n - 3) % 3 = n % 3 := by omega
    rw [h1, h2, hmod]
  have ha_succ : ∀ k, P16624008680835494084.a (k + 1) =
      P16624008680835494084.a k + P16624008680835494084.f1 (k + 1) := by
    intro k
    simp only [P16624008680835494084.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have ha0 : P16624008680835494084.a 0 = 3 := by
    norm_num [P16624008680835494084.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0]
  have ha1 : P16624008680835494084.a 1 = 4 := by
    norm_num [P16624008680835494084.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1]
  have ha2 : P16624008680835494084.a 2 = 5 := by
    norm_num [P16624008680835494084.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P16624008680835494084.a 3 = 9 := by
    norm_num [P16624008680835494084.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hmain : ∀ n, P16624008680835494084.a n = P13199548698468958868.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hlt4 : n < 4
    · interval_cases n <;>
        simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · have hn4 : 4 ≤ n := by omega
      have e1 : P16624008680835494084.a n =
          P16624008680835494084.a (n - 1) + P16624008680835494084.f1 n := by
        have h := ha_succ (n - 1)
        have e : n - 1 + 1 = n := by omega
        rw [e] at h
        exact h
      have e2 : P16624008680835494084.a (n - 3) =
          P16624008680835494084.a (n - 4) + P16624008680835494084.f1 (n - 3) := by
        have h := ha_succ (n - 4)
        have e : n - 4 + 1 = n - 3 := by omega
        rw [e] at h
        exact h
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      rw [hb_rec n hn4, ← ih1, ← ih3, ← ih4, e1, hf_period n hn4]
      linarith [e2]
  have hrhs : A047249 (n + 1) = P13199548698468958868.a n := by
    simp [A047249]
  rw [hrhs]
  exact hmain n
