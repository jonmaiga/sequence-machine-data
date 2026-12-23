import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7-floor(-a(n-2))` with `a(0)=1, a(1)=5` -/
theorem A047383.P964380353709139743.correct : A047383.P964380353709139743.Spec := by
  unfold P964380353709139743.Spec
  have ha0 : P964380353709139743.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 5] : List ℤ) (fun n a => 7 - (-a (n - 2))) (show (0 : ℕ) < ([1, 5] : List ℤ).length by decide)
    exact h
  have ha1 : P964380353709139743.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 5] : List ℤ) (fun n a => 7 - (-a (n - 2))) (show (1 : ℕ) < ([1, 5] : List ℤ).length by decide)
    exact h
  have ha_step : ∀ n : ℕ, 2 ≤ n → P964380353709139743.a n = 7 - (- P964380353709139743.a (n - 2)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 5] : List ℤ) (fun n a => 7 - (-a (n - 2))) (show ([1, 5] : List ℤ).length ≤ n by simpa using hn)
    have h2 : n - 2 < n := by omega
    simp only [if_pos h2] at h
    exact h
  have hb_eq : ∀ n : ℕ, A047383.P13166064916328592741.a n = ⌈(7 * n + 2 : ℚ) / 2⌉ := by
    intro n
    simp [A047383.P13166064916328592741.a]
  have hb0 : A047383.P13166064916328592741.a 0 = 1 := by
    rw [hb_eq]
    first
      | decide
      | norm_num
  have hb1 : A047383.P13166064916328592741.a 1 = 5 := by
    rw [hb_eq]
    first
      | decide
      | norm_num
  have hb_step2 : ∀ n : ℕ, A047383.P13166064916328592741.a (n + 2) = A047383.P13166064916328592741.a n + 7 := by
    intro n
    have harg : (7 * ((n + 2 : ℕ) : ℚ) + 2) / 2 = (7 * (n : ℚ) + 2) / 2 + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hb_eq (n + 2), hb_eq n, harg]
    first
      | rw [Int.ceil_add_int]
      | simp
  have key : ∀ n : ℕ, P964380353709139743.a n = A047383.P13166064916328592741.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 2
      · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · exact ha0.trans hb0.symm
        · exact ha1.trans hb1.symm
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have hs := ha_step (k + 2) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        rw [hs, IH k (by omega), hb_step2 k]
        ring
  intro n
  simpa [A047383] using key n
