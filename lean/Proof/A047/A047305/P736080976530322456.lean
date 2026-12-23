import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=3` -/
theorem A047305.P736080976530322456.correct : A047305.P736080976530322456.Spec := by
  have hf0 : P736080976530322456.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P736080976530322456.f1] using h
  have hf1 : P736080976530322456.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P736080976530322456.f1] using h
  have hf2 : P736080976530322456.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P736080976530322456.f1] using h
  have hf3 : P736080976530322456.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P736080976530322456.f1] using h
  have hf4 : P736080976530322456.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P736080976530322456.f1] using h
  have hf5 : P736080976530322456.f1 5 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P736080976530322456.f1] using h
  have hf_formula : ∀ n, P736080976530322456.f1 n =
      if n = 0 then 2 else if n % 5 = 0 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn6 : n < 6
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3, hf4, hf5]
      · have hn : 6 ≤ n := by omega
        have hrec : P736080976530322456.f1 n =
            P736080976530322456.f1 (n - 5) ^ P736080976530322456.f1 (n - 1) := by
          have h := SequenceMachineLib.rec_of_le ([2, 1, 1, 1, 1, 3] : List ℕ)
            (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := n) (by simpa using hn)
          have h5lt : n - 5 < n := by omega
          have h1lt : n - 1 < n := by omega
          simpa [P736080976530322456.f1, h5lt, h1lt] using h
        have ih5 := ih (n - 5) (by omega)
        have ih1 := ih (n - 1) (by omega)
        rw [hrec, ih5, ih1]
        by_cases hm : n % 5 = 0
        · have hn0 : n ≠ 0 := by omega
          have h5ne : n - 5 ≠ 0 := by omega
          have h5mod : (n - 5) % 5 = 0 := by omega
          have h1ne : n - 1 ≠ 0 := by omega
          have h1mod : (n - 1) % 5 ≠ 0 := by omega
          simp [hm, hn0, h5ne, h5mod, h1ne, h1mod]
        · have hn0 : n ≠ 0 := by omega
          have h5ne : n - 5 ≠ 0 := by omega
          have h5mod : (n - 5) % 5 ≠ 0 := by omega
          simp [hm, hn0, h5ne, h5mod]
  have hf_step : ∀ n, 6 ≤ n →
      P736080976530322456.f1 n = P736080976530322456.f1 (n - 5) := by
    intro n hn
    rw [hf_formula n, hf_formula (n - 5)]
    by_cases hm : n % 5 = 0
    · have hn0 : n ≠ 0 := by omega
      have h5ne : n - 5 ≠ 0 := by omega
      have h5mod : (n - 5) % 5 = 0 := by omega
      simp [hm, hn0, h5ne, h5mod]
    · have hn0 : n ≠ 0 := by omega
      have h5ne : n - 5 ≠ 0 := by omega
      have h5mod : (n - 5) % 5 ≠ 0 := by omega
      simp [hm, hn0, h5ne, h5mod]
  have ha0 : P736080976530322456.a 0 = 2 := by
    norm_num [P736080976530322456.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0]
  have ha1 : P736080976530322456.a 1 = 3 := by
    norm_num [P736080976530322456.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1]
  have ha2 : P736080976530322456.a 2 = 4 := by
    norm_num [P736080976530322456.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P736080976530322456.a 3 = 5 := by
    norm_num [P736080976530322456.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha4 : P736080976530322456.a 4 = 6 := by
    norm_num [P736080976530322456.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha5 : P736080976530322456.a 5 = 9 := by
    norm_num [P736080976530322456.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hf5]
  have hb0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have ha_step : ∀ m, 1 ≤ m → P736080976530322456.a m =
      P736080976530322456.a (m - 1) + P736080976530322456.f1 m := by
    intro m hm
    have e : (m - 1) + 1 = m := by omega
    simp only [P736080976530322456.a, SequenceMachineLib.memo_apply]
    rw [e, Finset.sum_range_succ]
  have key : ∀ n, (P736080976530322456.a n : ℤ) =
      SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn6 : n < 6
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, ha5,
          hb0, hb1, hb2, hb3, hb4, hb5]
      · have hn : 6 ≤ n := by omega
        have hlen1 : ([2, 1, 1, 1, 1, 1] : List ℤ).length ≤ n := by simp; omega
        have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by simp; omega
        have hlag := SequenceMachineLib.ogf_eq_lags [2, 1, 1, 1, 1, 1]
          [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
        norm_num [Finset.sum_range_succ] at hlag
        have ih1 := ih (n - 1) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ih6 := ih (n - 6) (by omega)
        have stepn : (P736080976530322456.a n : ℤ) =
            (P736080976530322456.a (n - 1) : ℤ) +
              (P736080976530322456.f1 n : ℤ) := by
          have h := ha_step n (by omega)
          exact_mod_cast h
        have step5 : (P736080976530322456.a (n - 5) : ℤ) =
            (P736080976530322456.a (n - 6) : ℤ) +
              (P736080976530322456.f1 (n - 5) : ℤ) := by
          have h := ha_step (n - 5) (by omega)
          have e : (n - 5) - 1 = n - 6 := by omega
          rw [e] at h
          exact_mod_cast h
        have hfn : (P736080976530322456.f1 n : ℤ) =
            (P736080976530322456.f1 (n - 5) : ℤ) := by
          exact_mod_cast hf_step n hn
        linarith [hlag, ih1, ih5, ih6, stepn, step5, hfn]
  intro n
  simpa [A047305, A047305.P12762120673703858608.a,
    SequenceMachineLib.memo_apply] using key n
