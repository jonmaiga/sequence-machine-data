import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(1, 5*2*n)/4)` -/
theorem A047219.P11331553361097441530.correct : A047219.P11331553361097441530.Spec := by
  intro n
  have hb0 : A047219.P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3] (fun n a => a (n - 2) + 5) (n := 0) (by decide)
    simpa [A047219.P1237294872039489274.a] using h
  have hb1 : A047219.P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3] (fun n a => a (n - 2) + 5) (n := 1) (by decide)
    simpa [A047219.P1237294872039489274.a] using h
  have hrec : ∀ m, 2 ≤ m → A047219.P1237294872039489274.a m = A047219.P1237294872039489274.a (m - 2) + 5 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [1, 3] (fun n a => a (n - 2) + 5) (n := m) (by simpa using hm)
    have hlt : m - 2 < m := by omega
    simpa [A047219.P1237294872039489274.a, hlt] using h
  have hform : ∀ k, A047219.P1237294872039489274.a (2 * k) = 1 + 5 * k ∧ A047219.P1237294872039489274.a (2 * k + 1) = 3 + 5 * k := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hb0, by simpa using hb1⟩
    | succ k ih =>
      constructor
      · have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e1, hrec (2 * k + 2) (by omega), show 2 * k + 2 - 2 = 2 * k by omega, ih.1]
        ring
      · have e1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [e1, hrec ((2 * k + 1) + 2) (by omega), show (2 * k + 1) + 2 - 2 = 2 * k + 1 by omega, ih.2]
        ring
  have hxor : ∀ t, Nat.xor 1 (5 * (2 * t)) = 5 * (2 * t) + 1 := by
    intro t
    have he : Even (5 * (2 * t)) := ⟨5 * t, by ring⟩
    have h := Nat.xor_one_of_even he
    simpa [Nat.xor_comm] using h
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    rw [hn]
    simp only [P11331553361097441530.a, A047219, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, hxor (2 * k), (hform k).1, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  · have hn : n = 2 * k + 1 := hk
    rw [hn]
    simp only [P11331553361097441530.a, A047219, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, hxor (2 * k + 1), (hform k).2, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
