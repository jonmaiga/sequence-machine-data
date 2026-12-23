import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((3x+2x^2)/(1-x-x^2+x^3))` -/
theorem A047218.P14272729933709481106.correct : A047218.P14272729933709481106.Spec := by
  show ∀ n, P14272729933709481106.a n = A047218 (n + 1)
  have ha : ∀ k : ℕ, P14272729933709481106.a k =
      SequenceMachineLib.ogf [0, 3, 2] [1, -1, -1, 1] k := by
    intro k
    simp [P14272729933709481106.a]
  have hb : ∀ k : ℕ, A047218 (k + 1) = ⌊(5 : ℚ) * ((k : ℚ) + 1) / 2⌋ - 2 := by
    intro k
    simp [A047218, A047218.P12362791311827323868.a]
  have hfloor : ∀ x : ℚ, ⌊x + 5⌋ = ⌊x⌋ + 5 := by
    intro x
    have e : x + 5 = ((((x + 1) + 1) + 1) + 1) + 1 := by ring
    rw [e]
    simp only [Int.floor_add_one]
    ring
  have hstep : ∀ k : ℕ, A047218 (k + 2 + 1) = A047218 (k + 1) + 5 := by
    intro k
    rw [hb (k + 2), hb k]
    have harg : (5 : ℚ) * (((k + 2 : ℕ) : ℚ) + 1) / 2 =
        (5 : ℚ) * ((k : ℚ) + 1) / 2 + 5 := by
      push_cast
      ring
    rw [harg, hfloor]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;>
        simp only [← ha] <;>
        simp [Finset.sum_range_succ, List.getD, ih, hb] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hL : P14272729933709481106.a (m + 3) =
          P14272729933709481106.a (m + 2) + P14272729933709481106.a (m + 1) -
            P14272729933709481106.a m := by
        rw [ha (m + 3), ha (m + 2), ha (m + 1), ha m,
          SequenceMachineLib.ogf_eq_lags [0, 3, 2] [1, -1, -1, 1] (m + 3)
            (by show 3 ≤ m + 3; omega) (by show 4 ≤ m + 3 + 1; omega)]
        simp [Finset.sum_range_succ, List.getD] <;> ring
      have hs1 : A047218 (m + 3 + 1) = A047218 (m + 1 + 1) + 5 := hstep (m + 1)
      have hs2 : A047218 (m + 2 + 1) = A047218 (m + 1) + 5 := hstep m
      rw [hL, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega), hs1, hs2]
      ring
