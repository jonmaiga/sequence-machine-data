import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, 2+3*n)` -/
theorem A047230.P11589180979498009990.correct : A047230.P11589180979498009990.Spec := by
  have hrec : ∀ m : ℕ, 1 ≤ m →
      A047230.P12586353145580073766.a m =
        6 * ((m : ℤ) + 1) - A047230.P12586353145580073766.a (m - 1) - 5 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([3] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := m) (by simpa using hm)
    have hlt : m - 1 < m := by omega
    simp only [A047230.P12586353145580073766.a]
    rw [h]
    simp [hlt]
  have hb0 : A047230.P12586353145580073766.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by simp)
    simpa [A047230.P12586353145580073766.a] using h
  have hb1 : A047230.P12586353145580073766.a 1 = 4 := by
    rw [hrec 1 (by omega)]
    norm_num [hb0]
  have key : ∀ k : ℕ,
      ((Nat.xor 1 (2 + 3 * (2 * k)) : ℤ) =
        A047230.P12586353145580073766.a (2 * k)) ∧
      ((Nat.xor 1 (2 + 3 * (2 * k + 1)) : ℤ) =
        A047230.P12586353145580073766.a (2 * k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [mul_zero, add_zero]
        rw [hb0]
        decide
      · simp only [mul_zero, zero_add, mul_one]
        rw [hb1]
        decide
    | succ k ih =>
      obtain ⟨_, ih_odd⟩ := ih
      have hx1 : Nat.xor 1 (2 + 3 * (2 * k + 1)) = 6 * k + 4 := by
        have hodd : Odd (2 + 3 * (2 * k + 1)) := ⟨3 * k + 2, by ring⟩
        have h : Nat.xor 1 (2 + 3 * (2 * k + 1)) = (2 + 3 * (2 * k + 1)) - 1 := by
          simpa [Nat.xor_comm] using (Nat.xor_one_of_odd hodd : Nat.xor (2 + 3 * (2 * k + 1)) 1 = (2 + 3 * (2 * k + 1)) - 1)
        rw [h]
        omega
      have hx2 : Nat.xor 1 (2 + 3 * (2 * k + 2)) = 6 * k + 9 := by
        have heven : Even (2 + 3 * (2 * k + 2)) := ⟨3 * k + 4, by ring⟩
        have h : Nat.xor 1 (2 + 3 * (2 * k + 2)) = (2 + 3 * (2 * k + 2)) + 1 := by
          simpa [Nat.xor_comm] using (Nat.xor_one_of_even heven : Nat.xor (2 + 3 * (2 * k + 2)) 1 = (2 + 3 * (2 * k + 2)) + 1)
        rw [h]
        ring
      have hx3 : Nat.xor 1 (2 + 3 * (2 * k + 3)) = 6 * k + 10 := by
        have hodd : Odd (2 + 3 * (2 * k + 3)) := ⟨3 * k + 5, by ring⟩
        have h : Nat.xor 1 (2 + 3 * (2 * k + 3)) = (2 + 3 * (2 * k + 3)) - 1 := by
          simpa [Nat.xor_comm] using (Nat.xor_one_of_odd hodd : Nat.xor (2 + 3 * (2 * k + 3)) 1 = (2 + 3 * (2 * k + 3)) - 1)
        rw [h]
        omega
      have hfirst : ((Nat.xor 1 (2 + 3 * (2 * k + 2)) : ℤ)) =
          A047230.P12586353145580073766.a (2 * k + 2) := by
        rw [hrec (2 * k + 2) (by omega)]
        have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
        rw [hsub, ← ih_odd, hx2, hx1]
        push_cast
        ring
      have hsecond : ((Nat.xor 1 (2 + 3 * (2 * k + 3)) : ℤ)) =
          A047230.P12586353145580073766.a (2 * k + 3) := by
        rw [hrec (2 * k + 3) (by omega)]
        have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
        rw [hsub, ← hfirst, hx3, hx2]
        push_cast
        ring
      refine ⟨?_, ?_⟩
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e]
        exact hfirst
      · have e : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [e]
        exact hsecond
  intro n
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have hn2 : n = 2 * k := by
      rw [hk]
      ring
    subst hn2
    simp only [A047230.P11589180979498009990.a, A047230, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    exact (key k).1
  · obtain ⟨k, hk⟩ := hn
    subst hk
    simp only [A047230.P11589180979498009990.a, A047230, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    exact (key k).2
