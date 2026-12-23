import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=3` -/
theorem A047380.P2995105034610161474.correct : A047380.P2995105034610161474.Spec := by
  show ∀ n, (P2995105034610161474.a n : ℤ) = A047380 (n + 1)
  have hf0 : P2995105034610161474.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P2995105034610161474.f1] using h
  have hf1 : P2995105034610161474.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P2995105034610161474.f1] using h
  have hf2 : P2995105034610161474.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P2995105034610161474.f1] using h
  have hf3 : P2995105034610161474.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P2995105034610161474.f1] using h
  have hf4 : P2995105034610161474.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P2995105034610161474.f1] using h
  have hstep_f : ∀ n, 5 ≤ n →
      P2995105034610161474.f1 n =
        SequenceMachineLib.digitalRoot (P2995105034610161474.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([1, 1, 2, 1, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 1, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P2995105034610161474.f1, hlt] using h
  have hf : ∀ n, 1 ≤ n → P2995105034610161474.f1 n =
      if n % 4 = 1 then 1 else if n % 4 = 2 then 2 else if n % 4 = 3 then 1 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        by_cases hn5 : 5 ≤ n
        · rw [hstep_f n hn5, ih (n - 4) (by omega) (by omega)]
          by_cases h1 : n % 4 = 1
          · have hm1 : (n - 4) % 4 = 1 := by omega
            rw [if_pos hm1, if_pos h1]
            norm_num [SequenceMachineLib.digitalRoot]
          · by_cases h2 : n % 4 = 2
            · have hm1 : (n - 4) % 4 ≠ 1 := by omega
              have hm2 : (n - 4) % 4 = 2 := by omega
              rw [if_neg hm1, if_pos hm2, if_neg h1, if_pos h2]
              norm_num [SequenceMachineLib.digitalRoot]
            · by_cases h3 : n % 4 = 3
              · have hm1 : (n - 4) % 4 ≠ 1 := by omega
                have hm2 : (n - 4) % 4 ≠ 2 := by omega
                have hm3 : (n - 4) % 4 = 3 := by omega
                rw [if_neg hm1, if_neg hm2, if_pos hm3, if_neg h1, if_neg h2, if_pos h3]
                norm_num [SequenceMachineLib.digitalRoot]
              · have hm1 : (n - 4) % 4 ≠ 1 := by omega
                have hm2 : (n - 4) % 4 ≠ 2 := by omega
                have hm3 : (n - 4) % 4 ≠ 3 := by omega
                rw [if_neg hm1, if_neg hm2, if_neg hm3, if_neg h1, if_neg h2, if_neg h3]
                norm_num [SequenceMachineLib.digitalRoot]
        · have hnlt : n < 5 := by omega
          interval_cases n
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
          · rw [hf4]; norm_num
  have hshift : ∀ n, 5 ≤ n →
      P2995105034610161474.f1 n = P2995105034610161474.f1 (n - 4) := by
    intro n hn
    rw [hf n (by omega), hf (n - 4) (by omega)]
    have hmod : (n - 4) % 4 = n % 4 := by omega
    rw [hmod]
  have ha : ∀ n, P2995105034610161474.a n =
      ∑ j ∈ Finset.range (n + 1), P2995105034610161474.f1 j := by
    intro n
    simp [P2995105034610161474.a]
  have hS_succ : ∀ m, P2995105034610161474.a (m + 1) =
      P2995105034610161474.a m + P2995105034610161474.f1 (m + 1) := by
    intro m
    rw [ha (m + 1), ha m, Finset.sum_range_succ]
  have hb0 : A047380.P303040601324258645.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb1 : A047380.P303040601324258645.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb2 : A047380.P303040601324258645.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb3 : A047380.P303040601324258645.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb4 : A047380.P303040601324258645.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb_step : ∀ n, 5 ≤ n → A047380.P303040601324258645.a n =
      A047380.P303040601324258645.a (n - 1) + A047380.P303040601324258645.a (n - 4) -
        A047380.P303040601324258645.a (n - 5) := by
    intro n hn
    have hlen : ([(1 : ℤ), 2, 4, 5, 8] : List ℤ).length ≤ n := by simpa using hn
    have hlt1 : n - 1 < n := by omega
    have hlt4 : n - 4 < n := by omega
    have hlt5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    simpa [A047380.P303040601324258645.a, hlt1, hlt4, hlt5] using h
  have hmain : ∀ n, (P2995105034610161474.a n : ℤ) =
      A047380.P303040601324258645.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · have hb := hb_step n hn
          have hSn : P2995105034610161474.a n =
              P2995105034610161474.a (n - 1) + P2995105034610161474.f1 n := by
            have h := hS_succ (n - 1)
            have e : n - 1 + 1 = n := by omega
            rw [e] at h
            exact h
          have hS4 : P2995105034610161474.a (n - 4) =
              P2995105034610161474.a (n - 5) + P2995105034610161474.f1 (n - 4) := by
            have h := hS_succ (n - 5)
            have e : n - 5 + 1 = n - 4 := by omega
            rw [e] at h
            exact h
          have hfshift := hshift n hn
          have ih1 := ih (n - 1) (by omega)
          have ih4 := ih (n - 4) (by omega)
          have ih5 := ih (n - 5) (by omega)
          have hSnZ : (P2995105034610161474.a n : ℤ) =
              (P2995105034610161474.a (n - 1) : ℤ) + (P2995105034610161474.f1 n : ℤ) := by
            omega
          have hS4Z : (P2995105034610161474.a (n - 4) : ℤ) =
              (P2995105034610161474.a (n - 5) : ℤ) +
                (P2995105034610161474.f1 (n - 4) : ℤ) := by
            omega
          have hfZ : (P2995105034610161474.f1 n : ℤ) =
              (P2995105034610161474.f1 (n - 4) : ℤ) := by
            omega
          rw [hb]
          omega
        · have hnlt : n < 5 := by omega
          interval_cases n
          · norm_num [ha, Finset.sum_range_succ, hf0, hb0]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hb1]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hb2]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb3]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb4]
  intro n
  simpa [A047380] using hmain n
