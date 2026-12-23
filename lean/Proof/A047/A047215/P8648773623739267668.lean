import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5-floor(-a(n-2))` with `a(0)=0, a(1)=2` -/
theorem A047215.P8648773623739267668.correct : A047215.P8648773623739267668.Spec := by
  unfold P8648773623739267668.Spec
  have ha0 : P8648773623739267668.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2] : List ℤ) (fun n a => 5 - (-a (n - 2))) (show (0 : ℕ) < ([0, 2] : List ℤ).length by decide)
    exact h
  have ha1 : P8648773623739267668.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2] : List ℤ) (fun n a => 5 - (-a (n - 2))) (show (1 : ℕ) < ([0, 2] : List ℤ).length by decide)
    exact h
  have ha_step : ∀ n : ℕ, 2 ≤ n → P8648773623739267668.a n = 5 - (-P8648773623739267668.a (n - 2)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 2] : List ℤ) (fun n a => 5 - (-a (n - 2))) (show ([0, 2] : List ℤ).length ≤ n by simpa using hn)
    have h2 : n - 2 < n := by omega
    simp only [if_pos h2] at h
    exact h
  have hb_eq : ∀ n : ℕ, A047215 n = ⌊(5 * (n : ℚ)) / 2⌋ := by
    intro n
    simp [A047215, A047215.P13086733239284223739.a]
  have hb0 : A047215 0 = 0 := by
    rw [hb_eq 0]
    norm_num
  have hb1 : A047215 1 = 2 := by
    rw [hb_eq 1]
    norm_num
  have hb_step : ∀ m : ℕ, A047215 (m + 2) = 5 + A047215 m := by
    intro m
    rw [hb_eq (m + 2), hb_eq m]
    have heq : (5 * ((m + 2 : ℕ) : ℚ)) / 2 = (5 * (m : ℚ)) / 2 + ((5 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq, Int.floor_add_intCast]
    ring
  have key_pair : ∀ n : ℕ, P8648773623739267668.a n = A047215 n ∧ P8648773623739267668.a (n + 1) = A047215 (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · exact ha0.trans hb0.symm
      · show P8648773623739267668.a 1 = A047215 1
        exact ha1.trans hb1.symm
    | succ m IH =>
      constructor
      · exact IH.2
      · show P8648773623739267668.a (m + 2) = A047215 (m + 2)
        have hs1 : P8648773623739267668.a (m + 2) = 5 + P8648773623739267668.a m := by
          have h := ha_step (m + 2) (by omega)
          simp only [Nat.add_sub_cancel] at h
          rw [h]
          ring
        have hs2 := hb_step m
        rw [hs1, hs2, IH.1]
  intro n
  exact (key_pair n).1
