import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*n-a(n-1)-2` with `a(0)=1` -/
theorem A047346.P2086457092135059181.correct : A047346.P2086457092135059181.Spec := by
  have ha0 : A047346.P2086457092135059181.a 0 = 1 := by
    unfold A047346.P2086457092135059181.a
    rw [SequenceMachineLib.rec_of_lt [1] (fun n a => (7 * n : ℤ) - a (n - 1) - 2) (by show (0 : ℕ) < 1; omega)]
    simp
  have ha_succ : ∀ n : ℕ, A047346.P2086457092135059181.a (n + 1) =
      7 * ((n : ℤ) + 1) - A047346.P2086457092135059181.a n - 2 := by
    intro n
    unfold A047346.P2086457092135059181.a
    rw [SequenceMachineLib.rec_of_le [1] (fun n a => (7 * n : ℤ) - a (n - 1) - 2) (n := n + 1) (by show (1 : ℕ) ≤ n + 1; omega)]
    simp
  have hb : ∀ n : ℕ, A047346 (n + 1) = (7 * (n : ℤ) + 2) / 2 := by
    intro n
    unfold A047346 A047346.P15338646507102872476.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    set z : ℤ := (7 * (n : ℤ) + 2) / 2 with hz
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have h1 : 2 * z ≤ 7 * (n : ℤ) + 2 := by omega
      have h1q : (2 : ℚ) * (z : ℚ) ≤ 7 * (n : ℚ) + 2 := by exact_mod_cast h1
      linarith
    · have h2 : 7 * (n : ℤ) + 2 < 2 * z + 2 := by omega
      have h2q : 7 * (n : ℚ) + 2 < (2 : ℚ) * (z : ℚ) + 2 := by exact_mod_cast h2
      linarith
  show ∀ n, A047346.P2086457092135059181.a n = A047346 (n + 1)
  intro n
  induction n with
  | zero =>
    rw [ha0, hb 0]
    norm_num
  | succ n ih =>
    rw [ha_succ n, ih, hb n, hb (n + 1)]
    push_cast
    omega
