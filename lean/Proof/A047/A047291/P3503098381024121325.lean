import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=2, a(4)=1` -/
theorem A047291.P3503098381024121325.correct : A047291.P3503098381024121325.Spec := by
  show ∀ n, (P3503098381024121325.a n : ℤ) = A047291 (n + 1)
  have hf0 : P3503098381024121325.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 2, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P3503098381024121325.f1] using h
  have hf1 : P3503098381024121325.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 2, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P3503098381024121325.f1] using h
  have hf2 : P3503098381024121325.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 2, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P3503098381024121325.f1] using h
  have hf3 : P3503098381024121325.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 2, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P3503098381024121325.f1] using h
  have hf4 : P3503098381024121325.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 3, 2, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P3503098381024121325.f1] using h
  have hf_step : ∀ n, 5 ≤ n →
      P3503098381024121325.f1 n =
        SequenceMachineLib.digitalRoot (P3503098381024121325.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([0, 1, 3, 2, 1] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 1, 3, 2, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P3503098381024121325.f1, hlt] using h
  have hdr : ∀ v : ℕ, v ≤ 9 → SequenceMachineLib.digitalRoot (v : ℤ) = v := by
    intro v hv
    interval_cases v <;> norm_num [SequenceMachineLib.digitalRoot]
  have hf_bound : ∀ n, P3503098381024121325.f1 n ≤ 9 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · rw [hf_step n hn, hdr _ (ih (n - 4) (by omega))]
          exact ih (n - 4) (by omega)
        · have hn5 : n < 5 := by omega
          interval_cases n <;> simp [hf0, hf1, hf2, hf3, hf4]
  have hf_period : ∀ n, 5 ≤ n →
      P3503098381024121325.f1 n = P3503098381024121325.f1 (n - 4) := by
    intro n hn
    rw [hf_step n hn, hdr _ (hf_bound (n - 4))]
  have hB0 : A047291.P10386418737795824372.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB1 : A047291.P10386418737795824372.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB2 : A047291.P10386418737795824372.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB3 : A047291.P10386418737795824372.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB4 : A047291.P10386418737795824372.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB_step : ∀ n, 5 ≤ n → A047291.P10386418737795824372.a n =
      A047291.P10386418737795824372.a (n - 1) +
        A047291.P10386418737795824372.a (n - 4) -
        A047291.P10386418737795824372.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 4, 6, 7] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    simpa [A047291.P10386418737795824372.a, h1, h4, h5] using h
  have ha : ∀ n, P3503098381024121325.a n =
      ∑ j ∈ Finset.range (n + 1), P3503098381024121325.f1 j := by
    intro n
    simp [P3503098381024121325.a]
  have ha_succ : ∀ m, P3503098381024121325.a (m + 1) =
      P3503098381024121325.a m + P3503098381024121325.f1 (m + 1) := by
    intro m
    rw [ha (m + 1), ha m]
    exact Finset.sum_range_succ _ _
  have hA : ∀ n, A047291 (n + 1) = A047291.P10386418737795824372.a n := by
    intro n
    simp [A047291]
  intro n
  rw [hA n]
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : 5 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have ih4 := ih (m + 4) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have ha5 : (P3503098381024121325.a (m + 5) : ℤ) =
            (P3503098381024121325.a (m + 4) : ℤ) +
              (P3503098381024121325.f1 (m + 5) : ℤ) := by
          have h := ha_succ (m + 4)
          have e : m + 4 + 1 = m + 5 := by omega
          rw [e] at h
          exact_mod_cast h
        have ha1 : (P3503098381024121325.a (m + 1) : ℤ) =
            (P3503098381024121325.a m : ℤ) +
              (P3503098381024121325.f1 (m + 1) : ℤ) := by
          exact_mod_cast ha_succ m
        have hfper : P3503098381024121325.f1 (m + 5) =
            P3503098381024121325.f1 (m + 1) := by
          have h := hf_period (m + 5) (by omega)
          have e : m + 5 - 4 = m + 1 := by omega
          rw [e] at h
          exact h
        have hfperc : (P3503098381024121325.f1 (m + 5) : ℤ) =
            (P3503098381024121325.f1 (m + 1) : ℤ) := by exact_mod_cast hfper
        have hb := hB_step (m + 5) (by omega)
        have e1 : m + 5 - 1 = m + 4 := by omega
        have e4 : m + 5 - 4 = m + 1 := by omega
        have e5 : m + 5 - 5 = m := by omega
        rw [e1, e4, e5] at hb
        omega
      · have hn5 : n < 5 := by omega
        interval_cases n
        · norm_num [ha, Finset.sum_range_succ, hf0, hB0]
        · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hB1]
        · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hB2]
        · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hB3]
        · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hB4]
