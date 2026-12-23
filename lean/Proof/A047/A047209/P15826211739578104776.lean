import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, and(1, n))]-1` -/
theorem A047209.P15826211739578104776.correct : A047209.P15826211739578104776.Spec := by
  unfold P15826211739578104776.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hA : ∀ m, A047209 (m + 1) = (P980479515713272986.a m : ℤ) := by
      intro m
      simp [A047209]
    rw [hA n]
    have hf0 : P15826211739578104776.f1 0 = 2 := by decide
    have hf1 : P15826211739578104776.f1 1 = 3 := by decide
    have hr0 : P980479515713272986.a 0 = 1 := by
      unfold P980479515713272986.a
      exact SequenceMachineLib.rec_of_lt _ _ (by decide)
    have hr1 : P980479515713272986.a 1 = 4 := by
      unfold P980479515713272986.a
      exact SequenceMachineLib.rec_of_lt _ _ (by decide)
    have ha0 : P15826211739578104776.a 0 = 1 := by
      simp [P15826211739578104776.a, hf0]
    have ha1 : P15826211739578104776.a 1 = 4 := by
      simp [P15826211739578104776.a, Finset.sum_range_succ, hf0, hf1]
    by_cases hn : n < 2
    · interval_cases n
      · norm_num [ha0, hr0]
      · norm_num [ha1, hr1]
    · have hn2 : 2 ≤ n := by omega
      have hlen : ([1, 4] : List ℕ).length ≤ n := by simp; omega
      have hrec : P980479515713272986.a n = P980479515713272986.a (n - 2) + 5 := by
        unfold P980479515713272986.a
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [show n - 2 < n by omega]
      have hsum : ∀ m, 1 ≤ m → P15826211739578104776.a m =
          P15826211739578104776.a (m - 1) + (P15826211739578104776.f1 m : ℤ) := by
        intro m hm
        simp only [P15826211739578104776.a, SequenceMachineLib.memo_apply]
        rw [show m - 1 + 1 = m by omega, Finset.sum_range_succ]
        push_cast
        ring
      have hfn : ∀ k, P15826211739578104776.f1 k = 2 + k % 2 := by
        intro k
        unfold P15826211739578104776.f1
        simp only [SequenceMachineLib.memo_apply]
        first
          | omega
          | (simp; omega)
          | (rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk])
      have hpair : (P15826211739578104776.f1 n : ℤ) +
          (P15826211739578104776.f1 (n - 1) : ℤ) = 5 := by
        rw [hfn n, hfn (n - 1)]
        have hmod : n % 2 + (n - 1) % 2 = 1 := by omega
        omega
      have ih2 := ih (n - 2) (by omega)
      rw [hA (n - 2)] at ih2
      have h1 := hsum n (by omega)
      have h2 := hsum (n - 1) (by omega)
      have h2' : n - 1 - 1 = n - 2 := by omega
      rw [h2'] at h2
      have hrecZ : (P980479515713272986.a n : ℤ) =
          (P980479515713272986.a (n - 2) : ℤ) + 5 := by exact_mod_cast hrec
      rw [h1, h2, ih2, hrecZ]
      omega
