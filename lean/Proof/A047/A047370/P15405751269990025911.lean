import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n%3)]-2` -/
theorem A047370.P15405751269990025911.correct : A047370.P15405751269990025911.Spec := by
  intro n
  have key : ∀ n, P15405751269990025911.a n =
      A047370.P11008166849489389461.a n := by
    have hstepL : ∀ m, P15405751269990025911.a (m + 1) =
        P15405751269990025911.a m +
          (P15405751269990025911.f1 (m + 1) : ℤ) := by
      intro m
      have hsum : (∑ j ∈ Finset.range (m + 1 + 1), P15405751269990025911.f1 j) =
          (∑ j ∈ Finset.range (m + 1), P15405751269990025911.f1 j) +
            P15405751269990025911.f1 (m + 1) :=
        Finset.sum_range_succ _ _
      simp only [P15405751269990025911.a, SequenceMachineLib.memo_apply]
      rw [hsum]
      push_cast
      ring
    have hfper : ∀ m, P15405751269990025911.f1 (m + 3) =
        P15405751269990025911.f1 m := by
      intro m
      have hmod : (m + 3) % 3 = m % 3 := by omega
      simp only [P15405751269990025911.f1, SequenceMachineLib.memo_apply, hmod]
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;>
          simp [P15405751269990025911.a, P15405751269990025911.f1,
            A047370.P11008166849489389461.a, Finset.sum_range_succ,
            SequenceMachineLib.rec_of_lt]
      · have hn4 : 4 ≤ n := by omega
        have hR : A047370.P11008166849489389461.a n =
            A047370.P11008166849489389461.a (n - 1) +
              A047370.P11008166849489389461.a (n - 3) -
                A047370.P11008166849489389461.a (n - 4) := by
          have hle : ([2, 3, 5, 9] : List ℤ).length ≤ n := hn4
          simp only [A047370.P11008166849489389461.a]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          simp [show n - 1 < n by omega, show n - 3 < n by omega,
            show n - 4 < n by omega]
        rw [hR, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega),
          ← ih (n - 4) (by omega)]
        have e1 : P15405751269990025911.a n =
            P15405751269990025911.a (n - 1) +
              (P15405751269990025911.f1 n : ℤ) := by
          have h := hstepL (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have e2 : P15405751269990025911.a (n - 3) =
            P15405751269990025911.a (n - 4) +
              (P15405751269990025911.f1 (n - 3) : ℤ) := by
          have h := hstepL (n - 4)
          rwa [show n - 4 + 1 = n - 3 by omega] at h
        have e3 : P15405751269990025911.f1 n =
            P15405751269990025911.f1 (n - 3) := by
          have h := hfper (n - 3)
          rwa [show n - 3 + 3 = n by omega] at h
        rw [e1, e2, e3]
        ring
  simp only [A047370, Nat.add_sub_cancel]
  exact key n
