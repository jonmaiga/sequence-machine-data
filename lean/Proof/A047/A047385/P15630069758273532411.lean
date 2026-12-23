import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-and(1, n)]-2` -/
theorem A047385.P15630069758273532411.correct : A047385.P15630069758273532411.Spec := by
  intro n
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 2⌋ = (((m / 2 : ℕ) : ℤ)) := by
    intro m
    rw [Int.floor_eq_iff]
    have hm_nat : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    have hmod : m % 2 < 2 := Nat.mod_lt m (by norm_num)
    have h1 : 2 * (m / 2) ≤ m := by omega
    have h2 : m < 2 * (m / 2) + 2 := by omega
    have h1q : (2 : ℚ) * ((m / 2 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < 2 * ((m / 2 : ℕ) : ℚ) + 2 := by exact_mod_cast h2
    have hcast : (((m / 2 : ℕ) : ℤ) : ℚ) = ((m / 2 : ℕ) : ℚ) :=
      Int.cast_natCast _
    constructor
    · rw [hcast]
      linarith
    · rw [hcast]
      linarith
  have hA : ∀ n : ℕ, A047385 (n + 1) = 4 * (n : ℤ) + 2 - (((n + 1) / 2 : ℕ) : ℤ) := by
    intro n
    have hf := hfloor (n + 1)
    push_cast at hf
    simp only [A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    rw [hf]
    push_cast
    ring
  induction n with
  | zero =>
    rw [hA 0]
    simp [P15630069758273532411.a, P15630069758273532411.f1]
  | succ k ih =>
    have ha : P15630069758273532411.a (k + 1)
        = P15630069758273532411.a k + P15630069758273532411.f1 (k + 1) := by
      simp only [P15630069758273532411.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
      ring
    have hf1 : P15630069758273532411.f1 (k + 1)
        = 4 - ((Nat.land 1 (k + 1) : ℕ) : ℤ) := by
      simp only [P15630069758273532411.f1, SequenceMachineLib.memo_apply]
    have hland : Nat.land 1 (k + 1) = (k + 1) % 2 := by first | simp | exact Nat.land_one_left _ | exact Nat.one_and _ | omega
    rw [ha, hf1, ih, hA k, hA (k + 1), hland]
    push_cast
    omega
