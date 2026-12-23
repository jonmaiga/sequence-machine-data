import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2` -/
theorem A047220.P7346835516599341718.correct : A047220.P7346835516599341718.Spec := by
  show ∀ n, (P7346835516599341718.a n : ℤ) = A047220 (n + 1)
  have hf0 : P7346835516599341718.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P7346835516599341718.f1] using h
  have hf1 : P7346835516599341718.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P7346835516599341718.f1] using h
  have hf2 : P7346835516599341718.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P7346835516599341718.f1] using h
  have hf3 : P7346835516599341718.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P7346835516599341718.f1] using h
  have hstep : ∀ n, 4 ≤ n →
      P7346835516599341718.f1 n =
        SequenceMachineLib.digitalRoot (P7346835516599341718.f1 (n - 3) : ℤ) := by
    intro n hn
    have hlen : ([0, 1, 2, 2] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 2] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := n) hlen
    simpa [P7346835516599341718.f1, hlt] using h
  have hf : ∀ n, P7346835516599341718.f1 n =
      if n = 0 then 0 else if n % 3 = 1 then 1 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · rw [hstep n hn, ih (n - 3) (by omega)]
          have hz : n ≠ 0 := by omega
          have hz2 : n - 3 ≠ 0 := by omega
          have hmod : (n - 3) % 3 = n % 3 := by omega
          rw [if_neg hz, if_neg hz2, hmod]
          split_ifs <;> norm_num [SequenceMachineLib.digitalRoot]
        · have hn4 : n < 4 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
  have hfstep : ∀ n, 4 ≤ n →
      P7346835516599341718.f1 n = P7346835516599341718.f1 (n - 3) := by
    intro n hn
    have hz : n ≠ 0 := by omega
    have hz2 : n - 3 ≠ 0 := by omega
    have hmod : (n - 3) % 3 = n % 3 := by omega
    rw [hf n, hf (n - 3), if_neg hz, if_neg hz2, hmod]
  have ha : ∀ n, P7346835516599341718.a n =
      ∑ j ∈ Finset.range (n + 1), P7346835516599341718.f1 j := by
    intro n
    simp [P7346835516599341718.a]
  have haSucc : ∀ m, P7346835516599341718.a (m + 1) =
      P7346835516599341718.a m + P7346835516599341718.f1 (m + 1) := by
    intro m
    simp [ha, Finset.sum_range_succ]
  have ha0 : P7346835516599341718.a 0 = 0 := by
    simp [ha, Finset.sum_range_succ, hf0]
  have ha1 : P7346835516599341718.a 1 = 1 := by
    simpa [ha0, hf1] using haSucc 0
  have ha2 : P7346835516599341718.a 2 = 3 := by
    simpa [ha1, hf2] using haSucc 1
  have ha3 : P7346835516599341718.a 3 = 5 := by
    simpa [ha2, hf3] using haSucc 2
  have hb0 : A047220.P4379332822883347461.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047220.P4379332822883347461.a] using h
  have hb1 : A047220.P4379332822883347461.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047220.P4379332822883347461.a] using h
  have hb2 : A047220.P4379332822883347461.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047220.P4379332822883347461.a] using h
  have hb3 : A047220.P4379332822883347461.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047220.P4379332822883347461.a] using h
  have hbstep : ∀ n, 4 ≤ n →
      A047220.P4379332822883347461.a n =
        A047220.P4379332822883347461.a (n - 1) +
          A047220.P4379332822883347461.a (n - 3) -
          A047220.P4379332822883347461.a (n - 4) := by
    intro n hn
    have hlen : ([0, 1, 3, 5] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    simpa [A047220.P4379332822883347461.a, h1, h3, h4] using h
  have key : ∀ n, (P7346835516599341718.a n : ℤ) =
      A047220.P4379332822883347461.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · have ih1 := ih (n - 1) (by omega)
          have ih3 := ih (n - 3) (by omega)
          have ih4 := ih (n - 4) (by omega)
          have hbn := hbstep n hn
          have han_nat : P7346835516599341718.a n =
              P7346835516599341718.a (n - 1) + P7346835516599341718.f1 n := by
            have h := haSucc (n - 1)
            have e : n - 1 + 1 = n := by omega
            rw [e] at h
            exact h
          have ha3_nat : P7346835516599341718.a (n - 3) =
              P7346835516599341718.a (n - 4) + P7346835516599341718.f1 (n - 3) := by
            have h := haSucc (n - 4)
            have e : n - 4 + 1 = n - 3 := by omega
            rw [e] at h
            exact h
          have han : (P7346835516599341718.a n : ℤ) =
              (P7346835516599341718.a (n - 1) : ℤ) +
                (P7346835516599341718.f1 n : ℤ) := by
            exact_mod_cast han_nat
          have ha3eq : (P7346835516599341718.a (n - 3) : ℤ) =
              (P7346835516599341718.a (n - 4) : ℤ) +
                (P7346835516599341718.f1 (n - 3) : ℤ) := by
            exact_mod_cast ha3_nat
          have hfeq : (P7346835516599341718.f1 n : ℤ) =
              (P7346835516599341718.f1 (n - 3) : ℤ) := by
            exact_mod_cast hfstep n hn
          omega
        · have hn4 : n < 4 := by omega
          interval_cases n
          · norm_num [ha0, hb0]
          · norm_num [ha1, hb1]
          · norm_num [ha2, hb2]
          · norm_num [ha3, hb3]
  intro n
  have heq : A047220 (n + 1) = A047220.P4379332822883347461.a n := by
    simp [A047220]
  rw [heq]
  exact key n
