import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n%3)]-1` -/
theorem A047296.P14106593742612687200.correct : A047296.P14106593742612687200.Spec := by
  have hf : ∀ j : ℕ, P14106593742612687200.f1 j = Nat.gcd 4 (j % 3) := by
    intro j
    simp [P14106593742612687200.f1]
  have ha_step : ∀ k : ℕ, P14106593742612687200.a (k + 1) =
      P14106593742612687200.a k + (P14106593742612687200.f1 (k + 1) : ℤ) := by
    intro k
    have hsum : (∑ j ∈ Finset.range (k + 1 + 1), P14106593742612687200.f1 j) =
        (∑ j ∈ Finset.range (k + 1), P14106593742612687200.f1 j) +
          P14106593742612687200.f1 (k + 1) := Finset.sum_range_succ _ _
    simp only [P14106593742612687200.a, SequenceMachineLib.memo_apply]
    rw [hsum]
    push_cast
    ring
  have ha_rec : ∀ m : ℕ, P14106593742612687200.a (m + 4) =
      P14106593742612687200.a (m + 3) + P14106593742612687200.a (m + 1) -
        P14106593742612687200.a m := by
    intro m
    have h1 := ha_step (m + 3)
    have h2 := ha_step m
    have e1 : m + 3 + 1 = m + 4 := by omega
    rw [e1] at h1
    have hper : P14106593742612687200.f1 (m + 4) = P14106593742612687200.f1 (m + 1) := by
      have hmod : (m + 4) % 3 = (m + 1) % 3 := by omega
      rw [hf (m + 4), hf (m + 1), hmod]
    rw [h1, h2]
    have hperZ : (P14106593742612687200.f1 (m + 4) : ℤ) =
        (P14106593742612687200.f1 (m + 1) : ℤ) := by rw [hper]
    rw [hperZ]
    ring
  have hb_rec : ∀ m : ℕ, P14236419836244817206.a (m + 4) =
      P14236419836244817206.a (m + 3) + P14236419836244817206.a (m + 1) -
        P14236419836244817206.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4)
      (by show 4 ≤ m + 4; omega)
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega,
      show m + 1 < m + 4 by omega, show m < m + 4 by omega, if_true] at h
    exact h
  have ha0 : P14106593742612687200.a 0 = 3 := by
    norm_num [P14106593742612687200.a, P14106593742612687200.f1, Finset.sum_range_succ]
  have ha1 : P14106593742612687200.a 1 = 4 := by
    norm_num [P14106593742612687200.a, P14106593742612687200.f1, Finset.sum_range_succ]
  have ha2 : P14106593742612687200.a 2 = 6 := by
    norm_num [P14106593742612687200.a, P14106593742612687200.f1, Finset.sum_range_succ]
  have ha3 : P14106593742612687200.a 3 = 10 := by
    norm_num [P14106593742612687200.a, P14106593742612687200.f1, Finset.sum_range_succ]
  have hb0 : P14236419836244817206.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0)
      (by show 0 < 4; omega)
    simpa [P14236419836244817206.a] using h
  have hb1 : P14236419836244817206.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1)
      (by show 1 < 4; omega)
    simpa [P14236419836244817206.a] using h
  have hb2 : P14236419836244817206.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2)
      (by show 2 < 4; omega)
    simpa [P14236419836244817206.a] using h
  have hb3 : P14236419836244817206.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3)
      (by show 3 < 4; omega)
    simpa [P14236419836244817206.a] using h
  have hmain : ∀ n : ℕ, P14106593742612687200.a n = P14236419836244817206.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [ha0, hb0]
        · rw [ha1, hb1]
        · rw [ha2, hb2]
        · rw [ha3, hb3]
      · push_neg at hn
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
        rw [ha_rec m, hb_rec m, ih m (by omega), ih (m + 1) (by omega),
          ih (m + 3) (by omega)]
  intro n
  exact hmain n
