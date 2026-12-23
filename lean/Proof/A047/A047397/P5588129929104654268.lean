import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4, a(4)=2` -/
theorem A047397.P5588129929104654268.correct : A047397.P5588129929104654268.Spec := by
  intro n
  have hf0v : P5588129929104654268.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by decide)
    simpa [P5588129929104654268.f1] using h
  have hf1v : P5588129929104654268.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by decide)
    simpa [P5588129929104654268.f1] using h
  have hf2v : P5588129929104654268.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by decide)
    simpa [P5588129929104654268.f1] using h
  have hf3v : P5588129929104654268.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by decide)
    simpa [P5588129929104654268.f1] using h
  have hf4v : P5588129929104654268.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by decide)
    simpa [P5588129929104654268.f1] using h
  have hb0v : A047397.P16389520956584538391.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047397.P16389520956584538391.a] using h
  have hb1v : A047397.P16389520956584538391.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047397.P16389520956584538391.a] using h
  have hb2v : A047397.P16389520956584538391.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047397.P16389520956584538391.a] using h
  have hb3v : A047397.P16389520956584538391.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047397.P16389520956584538391.a] using h
  have hb4v : A047397.P16389520956584538391.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047397.P16389520956584538391.a] using h
  have hf_rec : ∀ n, 5 ≤ n →
      P5588129929104654268.f1 n =
        P5588129929104654268.f1 (n - 4) ^ P5588129929104654268.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 4, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := n) (by simp; omega)
    have h4 : n - 4 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [P5588129929104654268.f1, h4, h2] using h
  have hB_rec : ∀ n, 5 ≤ n →
      A047397.P16389520956584538391.a n =
        A047397.P16389520956584538391.a (n - 1) +
          A047397.P16389520956584538391.a (n - 4) -
            A047397.P16389520956584538391.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simp; omega)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [A047397.P16389520956584538391.a, h1, h4, h5] using h
  have hf_val : ∀ n, 1 ≤ n → P5588129929104654268.f1 n =
      if n % 4 = 3 then 4 else if n % 4 = 0 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1
      by_cases hn5 : n < 5
      · interval_cases n <;> norm_num [hf1v, hf2v, hf3v, hf4v]
      · have hn5' : 5 ≤ n := by omega
        rw [hf_rec n hn5', ih (n - 4) (by omega) (by omega),
          ih (n - 2) (by omega) (by omega)]
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
          have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
          omega
        rcases hmod with hm | hm | hm | hm
        · have e1 : (n - 4) % 4 = 0 := by omega
          have e2 : (n - 2) % 4 = 2 := by omega
          rw [e1, e2, hm]
          norm_num
        · have e1 : (n - 4) % 4 = 1 := by omega
          have e2 : (n - 2) % 4 = 3 := by omega
          rw [e1, e2, hm]
          norm_num
        · have e1 : (n - 4) % 4 = 2 := by omega
          have e2 : (n - 2) % 4 = 0 := by omega
          rw [e1, e2, hm]
          norm_num
        · have e1 : (n - 4) % 4 = 3 := by omega
          have e2 : (n - 2) % 4 = 1 := by omega
          rw [e1, e2, hm]
          norm_num
  have hmain : ∀ n, ((∑ j ∈ Finset.range (n + 1), P5588129929104654268.f1 j) : ℤ) =
      A047397.P16389520956584538391.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n <;>
          norm_num [Finset.sum_range_succ, hf0v, hf1v, hf2v, hf3v, hf4v,
            hb0v, hb1v, hb2v, hb3v, hb4v]
      · have hn5' : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hB := hB_rec n hn5'
        have hfper : P5588129929104654268.f1 n = P5588129929104654268.f1 (n - 4) := by
          rw [hf_val n (by omega), hf_val (n - 4) (by omega)]
          have e : (n - 4) % 4 = n % 4 := by omega
          rw [e]
        have hfperZ : (P5588129929104654268.f1 n : ℤ) =
            (P5588129929104654268.f1 (n - 4) : ℤ) := by
          exact_mod_cast hfper
        have hstepZ : ((∑ j ∈ Finset.range (n + 1), P5588129929104654268.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range ((n - 1) + 1), P5588129929104654268.f1 j) : ℤ) +
              (P5588129929104654268.f1 n : ℤ) := by
          have hnat : (∑ j ∈ Finset.range (n + 1), P5588129929104654268.f1 j) =
              (∑ j ∈ Finset.range ((n - 1) + 1), P5588129929104654268.f1 j) +
                P5588129929104654268.f1 n := by
            have e : n + 1 = ((n - 1) + 1) + 1 := by omega
            have e2 : (n - 1) + 1 = n := by omega
            rw [e, Finset.sum_range_succ, e2]
          exact_mod_cast hnat
        have hdiffZ : ((∑ j ∈ Finset.range ((n - 4) + 1), P5588129929104654268.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range ((n - 5) + 1), P5588129929104654268.f1 j) : ℤ) +
              (P5588129929104654268.f1 (n - 4) : ℤ) := by
          have hnat : (∑ j ∈ Finset.range ((n - 4) + 1), P5588129929104654268.f1 j) =
              (∑ j ∈ Finset.range ((n - 5) + 1), P5588129929104654268.f1 j) +
                P5588129929104654268.f1 (n - 4) := by
            have e : (n - 4) + 1 = ((n - 5) + 1) + 1 := by omega
            have e2 : (n - 5) + 1 = n - 4 := by omega
            rw [e, Finset.sum_range_succ, e2]
          exact_mod_cast hnat
        linarith [hstepZ, hdiffZ, hfperZ, ih1, ih4, ih5, hB]
  simpa [P5588129929104654268.a, A047397, SequenceMachineLib.memo_apply] using hmain n
