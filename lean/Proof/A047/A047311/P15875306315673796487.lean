import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(5, n%3)]-1` -/
theorem A047311.P15875306315673796487.correct : A047311.P15875306315673796487.Spec := by
  have hb_step : ∀ m : ℕ, 1 ≤ m →
      P15875306315673796487.a m =
        P15875306315673796487.a (m - 1) + (P15875306315673796487.f1 m : ℤ) := by
    intro m hm
    have e : m - 1 + 1 = m := by omega
    have hsum : (∑ j ∈ Finset.range (m + 1), P15875306315673796487.f1 j) =
        (∑ j ∈ Finset.range m, P15875306315673796487.f1 j) +
          P15875306315673796487.f1 m :=
      Finset.sum_range_succ _ _
    simp only [P15875306315673796487.a, SequenceMachineLib.memo_apply]
    rw [e, hsum]
    push_cast
    ring
  have hfper : ∀ m : ℕ, 3 ≤ m →
      P15875306315673796487.f1 m = P15875306315673796487.f1 (m - 3) := by
    intro m hm
    have hmod : m % 3 = (m - 3) % 3 := by omega
    simp only [P15875306315673796487.f1, SequenceMachineLib.memo_apply]
    rw [hmod]
  have hr0 : A047311.P14346593823484831739.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hr1 : A047311.P14346593823484831739.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hr2 : A047311.P14346593823484831739.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hr3 : A047311.P14346593823484831739.a 3 = 11 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hb0 : P15875306315673796487.a 0 = 4 := by
    norm_num [P15875306315673796487.a, P15875306315673796487.f1,
      SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hb1 : P15875306315673796487.a 1 = 5 := by
    norm_num [P15875306315673796487.a, P15875306315673796487.f1,
      SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hb2 : P15875306315673796487.a 2 = 6 := by
    norm_num [P15875306315673796487.a, P15875306315673796487.f1,
      SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hb3 : P15875306315673796487.a 3 = 11 := by
    norm_num [P15875306315673796487.a, P15875306315673796487.f1,
      SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hRrec_gen : ∀ m : ℕ, 4 ≤ m →
      A047311.P14346593823484831739.a m =
        A047311.P14346593823484831739.a (m - 1) +
          A047311.P14346593823484831739.a (m - 3) -
            A047311.P14346593823484831739.a (m - 4) := by
    intro m hm
    have hlen : ([4, 5, 6, 11] : List ℤ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simp only [A047311.P14346593823484831739.a]
    rw [h]
    simp [h1, h3, h4]
  have key : ∀ n : ℕ, P15875306315673796487.a n =
      A047311.P14346593823484831739.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp [hb0, hb1, hb2, hb3, hr0, hr1, hr2, hr3]
    · push_neg at hn
      have hR := hRrec_gen n hn
      have hstepn := hb_step n (by omega)
      have hstep3 := hb_step (n - 3) (by omega)
      have e : n - 3 - 1 = n - 4 := by omega
      rw [e] at hstep3
      have hfcast : (P15875306315673796487.f1 n : ℤ) =
          (P15875306315673796487.f1 (n - 3) : ℤ) := by
        rw [hfper n (by omega)]
      have hbrec : P15875306315673796487.a n =
          P15875306315673796487.a (n - 1) + P15875306315673796487.a (n - 3) -
            P15875306315673796487.a (n - 4) := by
        rw [hstepn, hfcast, hstep3]
        ring
      rw [hR, hbrec, ih (n - 1) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega)]
  intro n
  simp only [A047311, Nat.add_sub_cancel]
  exact key n
