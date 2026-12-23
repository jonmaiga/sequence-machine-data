import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²]+or(1, n)` -/
theorem A047235.P14432967079754424682.correct : A047235.P14432967079754424682.Spec := by
  unfold A047235.P14432967079754424682.Spec
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even : ∀ k, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, hdiv_lor]
  have hlor_odd : ∀ k, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := rfl
      have d2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, hdiv_lor]
  have hb0 : A047235.P5560758299185322021.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(2 : ℤ)]) (step := fun n a => (6 * (n : ℤ) - a (n - 1))) (n := 0) (by decide)
    simpa [A047235.P5560758299185322021.a] using h
  have hbsucc : ∀ m, A047235.P5560758299185322021.a (m + 1) = 6 * ((m + 1 : ℕ) : ℤ) - A047235.P5560758299185322021.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le (seeds := [(2 : ℤ)]) (step := fun n a => (6 * (n : ℤ) - a (n - 1))) (n := m + 1) (by simp)
    simpa [A047235.P5560758299185322021.a, show m < m + 1 by omega] using h
  have ha_even : ∀ k, A047235.P14432967079754424682.a (2 * k) = 6 * (k : ℤ) + 2 := by
    intro k
    simp only [A047235.P14432967079754424682.a, A047235.P14432967079754424682.f1, SequenceMachineLib.memo_apply, hlor_even k]
    push_cast
    ring
  have ha_odd : ∀ k, A047235.P14432967079754424682.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    simp only [A047235.P14432967079754424682.a, A047235.P14432967079754424682.f1, SequenceMachineLib.memo_apply, hlor_odd k]
    push_cast
    ring
  have hsum : ∀ m, A047235.P14432967079754424682.a (m + 1) = 6 * ((m + 1 : ℕ) : ℤ) - A047235.P14432967079754424682.a m := by
    intro m
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with hm | hm
    · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      subst hk
      rw [ha_odd k, ha_even k]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      subst hk
      have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [hsucc, ha_even (k + 1), ha_odd k]
      push_cast
      ring
  have key : ∀ n, A047235.P14432967079754424682.a n = A047235.P5560758299185322021.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      cases n with
      | zero =>
        have h0 : A047235.P14432967079754424682.a 0 = 2 := by simpa using ha_even 0
        rw [h0, hb0]
      | succ m =>
        have IHm := IH m (Nat.lt_succ_self m)
        show A047235.P14432967079754424682.a (m + 1) = A047235.P5560758299185322021.a (m + 1)
        rw [hbsucc m, ← IHm]
        exact hsum m
  intro n
  have hR : A047235 (n + 1) = A047235.P5560758299185322021.a n := by
    simp [A047235]
  rw [hR]
  exact key n
