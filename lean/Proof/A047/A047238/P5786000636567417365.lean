import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `6*(n+1)-a(n-1)-10` with `a(0)=0` -/
theorem A047238.P5786000636567417365.correct : A047238.P5786000636567417365.Spec := by
  intro n
  have ha0 : P5786000636567417365.a 0 = 0 := by
    unfold P5786000636567417365.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)]
    decide
  have harec : ∀ n : ℕ, 1 ≤ n →
      P5786000636567417365.a n = (6 * (n + 1) : ℤ) - P5786000636567417365.a (n - 1) - 10 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    unfold P5786000636567417365.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [hlt]
  have heven : ∀ k : ℕ, A047238 (2 * k + 1) = 6 * (k : ℤ) := by
    intro k
    have hf : ⌊(3 * ((2 * k : ℕ) : ℚ)) / 2⌋ = 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    simp only [A047238, A047238.P14260397073045125418.a,
      SequenceMachineLib.memo_apply, hsub]
    rw [hf]
    ring
  have hodd : ∀ k : ℕ, A047238 (2 * k + 2) = 6 * (k : ℤ) + 2 := by
    intro k
    have hf : ⌊(3 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌋ = 3 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    simp only [A047238, A047238.P14260397073045125418.a,
      SequenceMachineLib.memo_apply, hsub]
    rw [hf]
    ring
  induction n with
  | zero =>
      rw [ha0]
      simpa using (heven 0).symm
  | succ n ih =>
      have hrec := harec (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrec
      rw [hrec, ih]
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have e1 : A047238 (k + k + 1) = 6 * (k : ℤ) := by
          rw [show k + k + 1 = 2 * k + 1 by omega]
          exact heven k
        have e2 : A047238 (k + k + 1 + 1) = 6 * (k : ℤ) + 2 := by
          rw [show k + k + 1 + 1 = 2 * k + 2 by omega]
          exact hodd k
        rw [e1, e2]
        push_cast
        ring
      · subst hk
        have e1 : A047238 (2 * k + 1 + 1) = 6 * (k : ℤ) + 2 := by
          rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
          exact hodd k
        have e2 : A047238 (2 * k + 1 + 1 + 1) = 6 * ((k + 1 : ℕ) : ℤ) := by
          rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega]
          exact heven (k + 1)
        rw [e1, e2]
        push_cast
        ring
