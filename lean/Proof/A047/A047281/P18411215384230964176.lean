import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-3)+7` with `a(0)=0, a(1)=3, a(2)=6` -/
theorem A047281.P18411215384230964176.correct : A047281.P18411215384230964176.Spec := by
  have ha0 : P18411215384230964176.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 6]) (step := fun n a => a (n - 3) + 7) (n := 0) (by decide)
    simpa [P18411215384230964176.a] using h
  have ha1 : P18411215384230964176.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 6]) (step := fun n a => a (n - 3) + 7) (n := 1) (by decide)
    simpa [P18411215384230964176.a] using h
  have ha2 : P18411215384230964176.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 6]) (step := fun n a => a (n - 3) + 7) (n := 2) (by decide)
    simpa [P18411215384230964176.a] using h
  have ha_step : ∀ n : ℕ, 3 ≤ n → P18411215384230964176.a n = P18411215384230964176.a (n - 3) + 7 := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 3, 6]) (step := fun n a => a (n - 3) + 7) (n := n) (by simpa using hn)
    simpa [P18411215384230964176.a, hlt] using h
  have hRHS : ∀ n : ℕ, A047281 (n + 1) = 3 * (n : ℤ) - 2 * ⌊(n : ℚ) / 3⌋ := by
    intro n
    simp [A047281, A047281.P516580499956932432.a]
  show ∀ n : ℕ, (P18411215384230964176.a n : ℤ) = A047281 (n + 1)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    rw [hRHS n]
    by_cases hn : n < 3
    · interval_cases n
      · norm_num [ha0]
      · norm_num [ha1]
      · norm_num [ha2]
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
      have hm := IH m (by omega)
      rw [hRHS m] at hm
      have hstep := ha_step (m + 3) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hfloor : ⌊(((m + 3 : ℕ) : ℚ) / 3)⌋ = ⌊(m : ℚ) / 3⌋ + 1 := by
        have heq : (((m + 3 : ℕ) : ℚ) / 3) = (m : ℚ) / 3 + 1 := by
          push_cast
          ring
        rw [heq, Int.floor_add_one]
      have hstepZ : (P18411215384230964176.a (m + 3) : ℤ) = (P18411215384230964176.a m : ℤ) + 7 := by
        exact_mod_cast hstep
      rw [hstepZ, hm, hfloor]
      push_cast
      ring
