import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047217.P15943088510138130167.correct : A047217.P15943088510138130167.Spec := by
  have hf_step : ∀ n : ℕ, 4 ≤ n →
      P15943088510138130167.f1 n = P15943088510138130167.f1 (n - 3) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have hlen : ([0, 1, 1, 3] : List ℕ).length ≤ n := hn
    unfold P15943088510138130167.f1
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have h1N : 3 * (m / 3) ≤ m := by omega
    have h2N : m < 3 * (m / 3) + 3 := by omega
    have h1Q : (3 : ℚ) * ((((m / 3 : ℕ) : ℤ)) : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast h1N
    have h2Q : (m : ℚ) < (3 : ℚ) * ((((m / 3 : ℕ) : ℤ)) : ℚ) + 3 := by
      exact_mod_cast h2N
    constructor
    · linarith
    · linarith
  have hB_step : ∀ n : ℕ, 4 ≤ n →
      A047217.P5680528817059073200.a n =
        A047217.P5680528817059073200.a (n - 1) +
        A047217.P5680528817059073200.a (n - 3) -
        A047217.P5680528817059073200.a (n - 4) := by
    intro n hn
    unfold A047217.P5680528817059073200.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hfloor n, hfloor (n - 1), hfloor (n - 3), hfloor (n - 4)]
    have d1 : (n - 3) / 3 + 1 = n / 3 := by omega
    have d2 : (n - 4) / 3 + 1 = (n - 1) / 3 := by omega
    have d1z : (((n - 3) / 3 : ℕ) : ℤ) + 1 = ((n / 3 : ℕ) : ℤ) := by
      exact_mod_cast d1
    have d2z : (((n - 4) / 3 : ℕ) : ℤ) + 1 = (((n - 1) / 3 : ℕ) : ℤ) := by
      exact_mod_cast d2
    have c1 : (((n - 1) : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have c3 : (((n - 3) : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have c4 : (((n - 4) : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    linarith [d1z, d2z, c1, c3, c4]
  have hsum_step : ∀ k : ℕ, 1 ≤ k →
      (P15943088510138130167.a k : ℤ) =
        (P15943088510138130167.a (k - 1) : ℤ) + (P15943088510138130167.f1 k : ℤ) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    have hnat : P15943088510138130167.a k =
        P15943088510138130167.a (k - 1) + P15943088510138130167.f1 k := by
      simp only [P15943088510138130167.a, SequenceMachineLib.memo_apply, hk1]
      rw [Finset.sum_range_succ]
    rw [hnat]
    simp only [Nat.cast_add]
  have key : ∀ n : ℕ, (P15943088510138130167.a n : ℤ) =
      A047217.P5680528817059073200.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [P15943088510138130167.a, P15943088510138130167.f1, A047217.P5680528817059073200.a, SequenceMachineLib.rec_of_lt, Finset.sum_range_succ, hfloor]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hs1 := hsum_step n (by omega)
        have hs3 := hsum_step (n - 3) (by omega)
        have e43 : n - 3 - 1 = n - 4 := by omega
        rw [e43] at hs3
        have hfc : (P15943088510138130167.f1 n : ℤ) =
            (P15943088510138130167.f1 (n - 3) : ℤ) := by
          rw [hf_step n hn4]
        linarith [hs1, hs3, hfc, ih1, ih3, ih4, hB_step n hn4]
  intro n
  rw [key n]
  simp [A047217]
