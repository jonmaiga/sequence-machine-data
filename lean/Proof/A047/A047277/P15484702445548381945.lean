import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(4*dr(3*n))%5]` -/
theorem A047277.P15484702445548381945.correct : A047277.P15484702445548381945.Spec := by
  have hf_eq : ∀ k : ℕ, k ≠ 0 →
      A047277.P15484702445548381945.f1 k = 4 * (1 + (3 * k - 1) % 9) % 5 := by
    intro k hk
    have hkZ : (k : ℤ) ≠ 0 := by exact_mod_cast hk
    have hne : (3 * (k : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) hkZ
    have hnat : (3 * (k : ℤ)).natAbs = 3 * k := by
      have hcast : (3 * (k : ℤ)) = ((3 * k : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast, Int.natAbs_natCast]
    simp only [A047277.P15484702445548381945.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne, hnat]
  have hf0 : A047277.P15484702445548381945.f1 0 = 0 := by
    simp [A047277.P15484702445548381945.f1, SequenceMachineLib.digitalRoot]
  have hf1 : A047277.P15484702445548381945.f1 1 = 2 := by
    rw [hf_eq 1 (by norm_num)]
  have hf2 : A047277.P15484702445548381945.f1 2 = 4 := by
    rw [hf_eq 2 (by norm_num)]
  have hf3 : A047277.P15484702445548381945.f1 3 = 1 := by
    rw [hf_eq 3 (by norm_num)]
  have hper : ∀ m : ℕ, 1 ≤ m →
      A047277.P15484702445548381945.f1 (m + 3) =
        A047277.P15484702445548381945.f1 m := by
    intro m hm
    rw [hf_eq (m + 3) (by omega), hf_eq m (by omega)]
    have hmod : (3 * (m + 3) - 1) % 9 = (3 * m - 1) % 9 := by
      have he : 3 * (m + 3) - 1 = (3 * m - 1) + 9 := by omega
      rw [he, Nat.add_mod_right]
    rw [hmod]
  have hsum_nat : ∀ n : ℕ, 1 ≤ n →
      A047277.P15484702445548381945.a n =
        A047277.P15484702445548381945.a (n - 1) +
          A047277.P15484702445548381945.f1 n := by
    intro n hn
    have hn1 : n - 1 + 1 = n := by omega
    simp only [A047277.P15484702445548381945.a, SequenceMachineLib.memo_apply]
    rw [hn1, Finset.sum_range_succ]
  have hs0 : A047277.P15484702445548381945.a 0 = 0 := by
    simp [A047277.P15484702445548381945.a, hf0]
  have hs1 : A047277.P15484702445548381945.a 1 = 2 := by
    have h := hsum_nat 1 (by norm_num)
    simpa [hs0, hf1] using h
  have hs2 : A047277.P15484702445548381945.a 2 = 6 := by
    have h := hsum_nat 2 (by norm_num)
    simpa [hs1, hf2] using h
  have hs3 : A047277.P15484702445548381945.a 3 = 7 := by
    have h := hsum_nat 3 (by norm_num)
    simpa [hs2, hf3] using h
  have hb0 : A047277.P1341365108916588062.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hb1 : A047277.P1341365108916588062.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hb2 : A047277.P1341365108916588062.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hb3 : A047277.P1341365108916588062.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hb_step : ∀ n : ℕ, 4 ≤ n →
      A047277.P1341365108916588062.a n =
        A047277.P1341365108916588062.a (n - 1) +
          A047277.P1341365108916588062.a (n - 3) -
            A047277.P1341365108916588062.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 6, 7] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047277.P1341365108916588062.a, h1, h3, h4] using h
  have main : ∀ n : ℕ,
      (A047277.P15484702445548381945.a n : ℤ) =
        A047277.P1341365108916588062.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hs0, hs1, hs2, hs3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have e1 : (A047277.P15484702445548381945.a n : ℤ) =
            (A047277.P15484702445548381945.a (n - 1) : ℤ) +
              (A047277.P15484702445548381945.f1 n : ℤ) := by
          have h := hsum_nat n (by omega)
          exact_mod_cast h
        have e2 := ih (n - 1) (by omega)
        have e3 := ih (n - 3) (by omega)
        have e4 := ih (n - 4) (by omega)
        have eB := hb_step n hn4
        have hdiff : (A047277.P15484702445548381945.a (n - 3) : ℤ) -
            (A047277.P15484702445548381945.a (n - 4) : ℤ) =
              (A047277.P15484702445548381945.f1 (n - 3) : ℤ) := by
          have h := hsum_nat (n - 3) (by omega)
          have e : n - 3 - 1 = n - 4 := by omega
          rw [e] at h
          have hc : (A047277.P15484702445548381945.a (n - 3) : ℤ) =
              (A047277.P15484702445548381945.a (n - 4) : ℤ) +
                (A047277.P15484702445548381945.f1 (n - 3) : ℤ) := by
            exact_mod_cast h
          linarith
        have eper : (A047277.P15484702445548381945.f1 n : ℤ) =
            (A047277.P15484702445548381945.f1 (n - 3) : ℤ) := by
          have h := hper (n - 3) (by omega)
          have e : n - 3 + 3 = n := by omega
          rw [e] at h
          exact_mod_cast h
        linarith
  intro n
  simpa [A047277] using main n
