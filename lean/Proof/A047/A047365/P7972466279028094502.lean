import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047365.P7972466279028094502.correct : A047365.P7972466279028094502.Spec := by
  show ∀ n, (P7972466279028094502.a n : ℤ) = A047365 (n + 1)
  have hf0 : P7972466279028094502.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P7972466279028094502.f1] using h
  have hf1 : P7972466279028094502.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P7972466279028094502.f1] using h
  have hf2 : P7972466279028094502.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P7972466279028094502.f1] using h
  have hf3 : P7972466279028094502.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P7972466279028094502.f1] using h
  have hf4 : P7972466279028094502.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P7972466279028094502.f1] using h
  have hstep_f : ∀ n, 5 ≤ n →
      P7972466279028094502.f1 n =
        SequenceMachineLib.digitalRoot (P7972466279028094502.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([0, 3, 1, 1, 2] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 3, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P7972466279028094502.f1, hlt] using h
  have hf : ∀ n, P7972466279028094502.f1 n =
      if n % 4 = 0 then (if n = 0 then 0 else 2) else if n % 4 = 1 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · rw [hstep_f n hn, ih (n - 4) (by omega)]
          have hm : (n - 4) % 4 = n % 4 := by omega
          rw [hm]
          have hz1 : n - 4 ≠ 0 := by omega
          have hz2 : n ≠ 0 := by omega
          rw [if_neg hz1, if_neg hz2]
          split_ifs <;> norm_num [SequenceMachineLib.digitalRoot]
        · have hn5 : n < 5 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
          · rw [hf4]; norm_num
  have hb0 : A047365.P9698596822571819951.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n b => b (n - 1) + b (n - 4) - b (n - 5)) (n := 0) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hb1 : A047365.P9698596822571819951.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n b => b (n - 1) + b (n - 4) - b (n - 5)) (n := 1) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hb2 : A047365.P9698596822571819951.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n b => b (n - 1) + b (n - 4) - b (n - 5)) (n := 2) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hb3 : A047365.P9698596822571819951.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n b => b (n - 1) + b (n - 4) - b (n - 5)) (n := 3) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hb4 : A047365.P9698596822571819951.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n b => b (n - 1) + b (n - 4) - b (n - 5)) (n := 4) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hstep_b : ∀ n, 5 ≤ n →
      A047365.P9698596822571819951.a n =
        A047365.P9698596822571819951.a (n - 1) +
          A047365.P9698596822571819951.a (n - 4) -
            A047365.P9698596822571819951.a (n - 5) := by
    intro n hn
    have hlen : ([0, 3, 4, 5, 7] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 5, 7] : List ℤ)
      (fun n b => b (n - 1) + b (n - 4) - b (n - 5)) (n := n) hlen
    simpa [A047365.P9698596822571819951.a, h1, h4, h5] using h
  have ha : ∀ n, P7972466279028094502.a n =
      ∑ j ∈ Finset.range (n + 1), P7972466279028094502.f1 j := by
    intro n
    simp [P7972466279028094502.a]
  have ha_succ_nat : ∀ m, P7972466279028094502.a (m + 1) =
      P7972466279028094502.a m + P7972466279028094502.f1 (m + 1) := by
    intro m
    rw [ha (m + 1), ha m, Finset.sum_range_succ]
  have hmain : ∀ n, (P7972466279028094502.a n : ℤ) =
      A047365.P9698596822571819951.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · have ih1 := ih (n - 1) (by omega)
          have ih4 := ih (n - 4) (by omega)
          have ih5 := ih (n - 5) (by omega)
          have hfn : P7972466279028094502.f1 n = P7972466279028094502.f1 (n - 4) := by
            rw [hf n, hf (n - 4)]
            have hm : (n - 4) % 4 = n % 4 := by omega
            rw [hm]
            have hz1 : n - 4 ≠ 0 := by omega
            have hz2 : n ≠ 0 := by omega
            rw [if_neg hz2, if_neg hz1]
          have e1 : (P7972466279028094502.a n : ℤ) =
              (P7972466279028094502.a (n - 1) : ℤ) +
                (P7972466279028094502.f1 n : ℤ) := by
            have hnat := ha_succ_nat (n - 1)
            have hnn : n - 1 + 1 = n := by omega
            rw [hnn] at hnat
            exact_mod_cast hnat
          have e4 : (P7972466279028094502.a (n - 4) : ℤ) =
              (P7972466279028094502.a (n - 5) : ℤ) +
                (P7972466279028094502.f1 (n - 4) : ℤ) := by
            have hnat := ha_succ_nat (n - 5)
            have hnn : n - 5 + 1 = n - 4 := by omega
            rw [hnn] at hnat
            exact_mod_cast hnat
          rw [hstep_b n hn, ← ih1, ← ih4, ← ih5, e1, e4, hfn]
          ring
        · have hn5 : n < 5 := by omega
          interval_cases n <;>
            norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4,
              hb0, hb1, hb2, hb3, hb4]
  intro n
  rw [hmain n]
  simp [A047365]
