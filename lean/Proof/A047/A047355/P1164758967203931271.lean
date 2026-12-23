import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-and(1, n)]-4` -/
theorem A047355.P1164758967203931271.correct : A047355.P1164758967203931271.Spec := by
  intro n
  have hland : ∀ m : ℕ, Nat.land 1 m = m % 2 := by
    intro m
    simp
  have hf_even : ∀ k : ℕ, P1164758967203931271.f1 (2 * k) = 4 := by
    intro k
    have hm : (2 * k) % 2 = 0 := by omega
    simp [P1164758967203931271.f1, hland, hm]
  have hf_odd : ∀ k : ℕ, P1164758967203931271.f1 (2 * k + 1) = 3 := by
    intro k
    have hm : (2 * k + 1) % 2 = 1 := by omega
    simp [P1164758967203931271.f1, hland, hm]
  have ha_succ : ∀ t : ℕ, P1164758967203931271.a (t + 1)
      = P1164758967203931271.a t + P1164758967203931271.f1 (t + 1) := by
    intro t
    simp only [P1164758967203931271.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hb0 : A047355.P9536349142779926897.a 0 = 0 := by
    simp [A047355.P9536349142779926897.a, SequenceMachineLib.rec_of_lt]
  have hb1 : A047355.P9536349142779926897.a 1 = 3 := by
    simp [A047355.P9536349142779926897.a, SequenceMachineLib.rec_of_lt]
  have hb_step : ∀ m : ℕ, 2 ≤ m →
      A047355.P9536349142779926897.a m
        = A047355.P9536349142779926897.a (m - 2) + 7 := by
    intro m hm
    have hlen : ([0, 3] : List ℕ).length ≤ m := by simpa using hm
    have hlt : m - 2 < m := by omega
    simp only [A047355.P9536349142779926897.a,
      SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have ha0 : P1164758967203931271.a 0 = 0 := by
    simp [P1164758967203931271.a, P1164758967203931271.f1]
  have ha1 : P1164758967203931271.a 1 = 3 := by
    have h := ha_succ 0
    have hf1 : P1164758967203931271.f1 (0 + 1) = 3 := by
      simpa using hf_odd 0
    rw [ha0, hf1] at h
    exact h
  have hA : ∀ m : ℕ, A047355 (m + 1)
      = (A047355.P9536349142779926897.a m : ℤ) := by
    intro m
    simp [A047355]
  have hpair : ∀ k : ℕ,
      P1164758967203931271.a (2 * k)
        = (A047355.P9536349142779926897.a (2 * k) : ℤ) ∧
      P1164758967203931271.a (2 * k + 1)
        = (A047355.P9536349142779926897.a (2 * k + 1) : ℤ) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa [hb0] using ha0
      · simpa [hb1] using ha1
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have ha_step1 : P1164758967203931271.a (2 * k + 1)
          = P1164758967203931271.a (2 * k) + 3 := by
        have h := ha_succ (2 * k)
        rw [hf_odd k] at h
        exact h
      have ha_step2 : P1164758967203931271.a (2 * k + 2)
          = P1164758967203931271.a (2 * k + 1) + 4 := by
        have h := ha_succ (2 * k + 1)
        have hf : P1164758967203931271.f1 (2 * k + 1 + 1) = 4 := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
          exact hf_even (k + 1)
        rw [hf] at h
        exact h
      have ha_step3 : P1164758967203931271.a (2 * k + 3)
          = P1164758967203931271.a (2 * k + 2) + 3 := by
        have h := ha_succ (2 * k + 2)
        have hf : P1164758967203931271.f1 (2 * k + 2 + 1) = 3 := by
          rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring]
          exact hf_odd (k + 1)
        rw [hf] at h
        exact h
      have hb2 : A047355.P9536349142779926897.a (2 * k + 2)
          = A047355.P9536349142779926897.a (2 * k) + 7 := by
        have h := hb_step (2 * k + 2) (by omega)
        have e : 2 * k + 2 - 2 = 2 * k := by omega
        rw [e] at h
        exact h
      have hb3 : A047355.P9536349142779926897.a (2 * k + 3)
          = A047355.P9536349142779926897.a (2 * k + 1) + 7 := by
        have h := hb_step (2 * k + 3) (by omega)
        have e : 2 * k + 3 - 2 = 2 * k + 1 := by omega
        rw [e] at h
        exact h
      have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
      have e3 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
      constructor
      · rw [e2, ha_step2, ha_step1, hb2]
        push_cast
        rw [ih0]
        ring
      · rw [e3, ha_step3, ha_step2, hb3]
        push_cast
        rw [ih1]
        ring
  rw [hA n]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show k + k = 2 * k by ring]
    exact (hpair k).1
  · rw [hk]
    exact (hpair k).2
