import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n+∑[n²%3]` -/
theorem A047212.P15292163831721680216.correct : A047212.P15292163831721680216.Spec := by
  have hfper : ∀ m : ℕ, P15292163831721680216.f1 (m + 3) = P15292163831721680216.f1 m := by
    intro m
    simp only [P15292163831721680216.f1, SequenceMachineLib.memo_apply]
    have h : (m + 3) ^ 2 = m ^ 2 + 3 * (2 * m + 3) := by ring
    rw [h]
    omega
  have hstep : ∀ t : ℕ, (P15292163831721680216.a (t + 1) : ℤ)
      = (P15292163831721680216.a t : ℤ) + 1 + (P15292163831721680216.f1 (t + 1) : ℤ) := by
    intro t
    simp only [P15292163831721680216.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hrecA : ∀ n : ℕ, (P15292163831721680216.a (n + 4) : ℤ)
      = (P15292163831721680216.a (n + 3) : ℤ) + (P15292163831721680216.a (n + 1) : ℤ)
        - (P15292163831721680216.a n : ℤ) := by
    intro n
    have e1 : (P15292163831721680216.a (n + 4) : ℤ)
        = (P15292163831721680216.a (n + 3) : ℤ) + 1
          + (P15292163831721680216.f1 (n + 4) : ℤ) := hstep (n + 3)
    have e2 := hstep n
    have hf : (P15292163831721680216.f1 (n + 4) : ℤ)
        = (P15292163831721680216.f1 (n + 1) : ℤ) := by
      have h := hfper (n + 1)
      have h3 : n + 1 + 3 = n + 4 := by ring
      rw [h3] at h
      exact congrArg (fun x : ℕ => (x : ℤ)) h
    linarith [e1, e2, hf]
  have key : ∀ n : ℕ, (P15292163831721680216.a n : ℤ)
      = A047212.P2417433116165128359.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;>
        norm_num [P15292163831721680216.a, P15292163831721680216.f1,
          A047212.P2417433116165128359.a,
          SequenceMachineLib.rec_of_lt, Finset.sum_range_succ]
    · push_neg at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have hb : A047212.P2417433116165128359.a (k + 4)
          = A047212.P2417433116165128359.a (k + 3)
            + A047212.P2417433116165128359.a (k + 1)
            - A047212.P2417433116165128359.a k := by
        simp only [A047212.P2417433116165128359.a]
        rw [SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
          (show ([0, 2, 4, 5] : List ℤ).length ≤ k + 4 by
            have hlen : ([0, 2, 4, 5] : List ℤ).length = 4 := by rfl
            omega)]
        have h1 : k + 3 < k + 4 := by omega
        have h2 : k + 1 < k + 4 := by omega
        have h3 : k < k + 4 := by omega
        simp [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega,
          show k + 4 - 4 = k by omega, h1, h2, h3]
      rw [hb, ← ih (k + 3) (by omega), ← ih (k + 1) (by omega), ← ih k (by omega)]
      exact hrecA k
  intro n
  simp only [A047212, Nat.add_sub_cancel]
  exact key n
