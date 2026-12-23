import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047313.P15722292836140727466.correct : A047313.P15722292836140727466.Spec := by
  show ∀ n, (P15722292836140727466.a n : ℤ) = A047313 (n + 1)
  have hA : ∀ n, A047313 (n + 1) = P15827640588781624304.a n := by
    intro n
    simp [A047313]
  have hf0 : P15722292836140727466.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P15722292836140727466.f1] using h
  have hf1 : P15722292836140727466.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P15722292836140727466.f1] using h
  have hf2 : P15722292836140727466.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P15722292836140727466.f1] using h
  have hf3 : P15722292836140727466.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P15722292836140727466.f1] using h
  have hf4 : P15722292836140727466.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P15722292836140727466.f1] using h
  have hb0 : P15827640588781624304.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P15827640588781624304.a] using h
  have hb1 : P15827640588781624304.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P15827640588781624304.a] using h
  have hb2 : P15827640588781624304.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P15827640588781624304.a] using h
  have hb3 : P15827640588781624304.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P15827640588781624304.a] using h
  have hb4 : P15827640588781624304.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P15827640588781624304.a] using h
  have hf_step : ∀ n, 5 ≤ n →
      P15722292836140727466.f1 n =
        SequenceMachineLib.digitalRoot (P15722292836140727466.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([1, 3, 1, 1, 2] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P15722292836140727466.f1, hlt] using h
  have hB_step : ∀ n, 5 ≤ n →
      P15827640588781624304.a n =
        P15827640588781624304.a (n - 1) + P15827640588781624304.a (n - 4) -
          P15827640588781624304.a (n - 5) := by
    intro n hn
    have hlen : ([1, 4, 5, 6, 8] : List ℤ).length ≤ n := by simpa using hn
    have hlt1 : n - 1 < n := by omega
    have hlt4 : n - 4 < n := by omega
    have hlt5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    simpa [P15827640588781624304.a, hlt1, hlt4, hlt5] using h
  have hd : ∀ m, SequenceMachineLib.digitalRoot (P15722292836140727466.f1 m : ℤ) =
      P15722292836140727466.f1 m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        by_cases hm : 5 ≤ m
        · have h1 : P15722292836140727466.f1 m = P15722292836140727466.f1 (m - 4) := by
            rw [hf_step m hm]
            exact ih (m - 4) (by omega)
          rw [h1]
          exact ih (m - 4) (by omega)
        · have hm5 : m < 5 := by omega
          interval_cases m
          · rw [hf0]; norm_num [SequenceMachineLib.digitalRoot]
          · rw [hf1]; norm_num [SequenceMachineLib.digitalRoot]
          · rw [hf2]; norm_num [SequenceMachineLib.digitalRoot]
          · rw [hf3]; norm_num [SequenceMachineLib.digitalRoot]
          · rw [hf4]; norm_num [SequenceMachineLib.digitalRoot]
  have ha_sum : ∀ n, P15722292836140727466.a n =
      ∑ j ∈ Finset.range (n + 1), P15722292836140727466.f1 j := by
    intro n
    simp [P15722292836140727466.a]
  have ha_step : ∀ m, P15722292836140727466.a (m + 1) =
      P15722292836140727466.a m + P15722292836140727466.f1 (m + 1) := by
    intro m
    have h := Finset.sum_range_succ (fun j => P15722292836140727466.f1 j) (m + 1)
    simp only [ha_sum (m + 1), ha_sum m]
    exact h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : 5 ≤ n
      · have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        rw [hA (n - 1)] at ih1
        rw [hA (n - 4)] at ih4
        rw [hA (n - 5)] at ih5
        have hfn : P15722292836140727466.f1 n = P15722292836140727466.f1 (n - 4) := by
          rw [hf_step n hn]
          exact hd (n - 4)
        have ha_n : P15722292836140727466.a n =
            P15722292836140727466.a (n - 1) + P15722292836140727466.f1 n := by
          have h := ha_step (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have ha_4 : P15722292836140727466.a (n - 4) =
            P15722292836140727466.a (n - 5) + P15722292836140727466.f1 (n - 4) := by
          have h := ha_step (n - 5)
          rwa [show n - 5 + 1 = n - 4 by omega] at h
        rw [hA n, hB_step n hn, ← ih1, ← ih4, ← ih5]
        have e1 : (P15722292836140727466.a n : ℤ) =
            (P15722292836140727466.a (n - 1) : ℤ) +
              (P15722292836140727466.f1 n : ℤ) := by exact_mod_cast ha_n
        have e2 : (P15722292836140727466.a (n - 4) : ℤ) =
            (P15722292836140727466.a (n - 5) : ℤ) +
              (P15722292836140727466.f1 (n - 4) : ℤ) := by exact_mod_cast ha_4
        rw [e1, e2, hfn]
        ring
      · have hn5 : n < 5 := by omega
        interval_cases n
        · norm_num [hA, ha_sum, Finset.sum_range_succ, hf0, hb0]
        · norm_num [hA, ha_sum, Finset.sum_range_succ, hf0, hf1, hb1]
        · norm_num [hA, ha_sum, Finset.sum_range_succ, hf0, hf1, hf2, hb2]
        · norm_num [hA, ha_sum, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb3]
        · norm_num [hA, ha_sum, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb4]
