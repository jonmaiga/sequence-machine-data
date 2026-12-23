import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(3*n-5)%5]` -/
theorem A047359.P4564894783181085140.correct : A047359.P4564894783181085140.Spec := by
  unfold P4564894783181085140.Spec
  intro n
  have hf : ∀ k : ℕ, P4564894783181085140.f1 k =
      SequenceMachineLib.digitalRoot ((3 * (k : ℤ) - 5)) % 5 := by
    intro k
    simp [P4564894783181085140.f1]
  have hf0 : P4564894783181085140.f1 0 = 0 := by
    rw [hf 0]
    decide
  have hf1 : P4564894783181085140.f1 1 = 2 := by
    rw [hf 1]
    decide
  have hf2 : P4564894783181085140.f1 2 = 1 := by
    rw [hf 2]
    decide
  have hf3 : P4564894783181085140.f1 3 = 4 := by
    rw [hf 3]
    decide
  have hf4 : P4564894783181085140.f1 4 = 2 := by
    rw [hf 4]
    decide
  have hper : ∀ k : ℕ, 1 ≤ k →
      P4564894783181085140.f1 (k + 3) = P4564894783181085140.f1 k := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      rw [show (1 : ℕ) + 3 = 4 from rfl, hf4, hf1]
    · have hk2 : 2 ≤ k := by omega
      rw [hf (k + 3), hf k]
      unfold SequenceMachineLib.digitalRoot
      have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
      have hne1 : (3 * (k : ℤ) - 5) ≠ 0 := by omega
      have hne2 : (3 * (((k + 3 : ℕ) : ℤ)) - 5) ≠ 0 := by omega
      rw [if_neg hne2, if_neg hne1]
      have e1 : (3 * (k : ℤ) - 5).natAbs = 3 * k - 5 := by
        have hcast : ((3 * k - 5 : ℕ) : ℤ) = 3 * (k : ℤ) - 5 := by omega
        rw [← hcast]
        simp
      have e2 : (3 * (((k + 3 : ℕ) : ℤ)) - 5).natAbs = 3 * (k + 3) - 5 := by
        have hcast : ((3 * (k + 3) - 5 : ℕ) : ℤ) =
            3 * (((k + 3 : ℕ) : ℤ)) - 5 := by omega
        rw [← hcast]
        simp
      rw [e2, e1]
      have hmod : (3 * (k + 3) - 5 - 1) % 9 = (3 * k - 5 - 1) % 9 := by omega
      rw [hmod]
  have hsucc : ∀ m : ℕ, P4564894783181085140.a (m + 1) =
      P4564894783181085140.a m + P4564894783181085140.f1 (m + 1) := by
    intro m
    unfold P4564894783181085140.a
    simp only [SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P4564894783181085140.a 0 = 0 := by
    simp [P4564894783181085140.a, hf0]
  have ha1 : P4564894783181085140.a 1 = 2 := by
    have h : P4564894783181085140.a 1 =
        P4564894783181085140.a 0 + P4564894783181085140.f1 1 := hsucc 0
    rw [ha0, hf1] at h
    exact h
  have ha2 : P4564894783181085140.a 2 = 3 := by
    have h : P4564894783181085140.a 2 =
        P4564894783181085140.a 1 + P4564894783181085140.f1 2 := hsucc 1
    rw [ha1, hf2] at h
    exact h
  have ha3 : P4564894783181085140.a 3 = 7 := by
    have h : P4564894783181085140.a 3 =
        P4564894783181085140.a 2 + P4564894783181085140.f1 3 := hsucc 2
    rw [ha2, hf3] at h
    exact h
  have hB0 : P14873890226332443488.a 0 = 0 := by
    unfold P14873890226332443488.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hB1 : P14873890226332443488.a 1 = 2 := by
    unfold P14873890226332443488.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hB2 : P14873890226332443488.a 2 = 3 := by
    unfold P14873890226332443488.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hB3 : P14873890226332443488.a 3 = 7 := by
    unfold P14873890226332443488.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hBrec : ∀ m : ℕ, 4 ≤ m → P14873890226332443488.a m =
      P14873890226332443488.a (m - 1) + P14873890226332443488.a (m - 3) -
      P14873890226332443488.a (m - 4) := by
    intro m hm
    unfold P14873890226332443488.a
    rw [SequenceMachineLib.rec_of_le _ _
      (show ([0, 2, 3, 7] : List ℤ).length ≤ m from hm)]
    dsimp only
    rw [if_pos (by omega : m - 1 < m), if_pos (by omega : m - 3 < m),
      if_pos (by omega : m - 4 < m)]
  have key : ∀ m : ℕ, ((P4564894783181085140.a m : ℕ) : ℤ) =
      P14873890226332443488.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · simp [ha0, hB0]
        · simp [ha1, hB1]
        · simp [ha2, hB2]
        · simp [ha3, hB3]
      · have hm4 : 4 ≤ m := by omega
        have h1nat : P4564894783181085140.a m =
            P4564894783181085140.a (m - 1) + P4564894783181085140.f1 m := by
          have h := hsucc (m - 1)
          rwa [show m - 1 + 1 = m by omega] at h
        have h2nat : P4564894783181085140.a (m - 3) =
            P4564894783181085140.a (m - 4) + P4564894783181085140.f1 (m - 3) := by
          have h := hsucc (m - 4)
          rwa [show m - 4 + 1 = m - 3 by omega] at h
        have hper' : P4564894783181085140.f1 m =
            P4564894783181085140.f1 (m - 3) := by
          have h := hper (m - 3) (by omega)
          rwa [show m - 3 + 3 = m by omega] at h
        rw [hBrec m hm4, ← ih (m - 1) (by omega), ← ih (m - 3) (by omega),
          ← ih (m - 4) (by omega)]
        have h1 : ((P4564894783181085140.a m : ℕ) : ℤ) =
            ((P4564894783181085140.a (m - 1) : ℕ) : ℤ) +
            ((P4564894783181085140.f1 m : ℕ) : ℤ) := by
          exact_mod_cast h1nat
        have h2 : ((P4564894783181085140.a (m - 3) : ℕ) : ℤ) =
            ((P4564894783181085140.a (m - 4) : ℕ) : ℤ) +
            ((P4564894783181085140.f1 (m - 3) : ℕ) : ℤ) := by
          exact_mod_cast h2nat
        have hp : ((P4564894783181085140.f1 m : ℕ) : ℤ) =
            ((P4564894783181085140.f1 (m - 3) : ℕ) : ℤ) := by
          exact_mod_cast hper'
        linarith
  have htarget : A047359 (n + 1) = P14873890226332443488.a n := by
    unfold A047359
    rw [show n + 1 - 1 = n by omega]
  rw [htarget]
  exact key n
