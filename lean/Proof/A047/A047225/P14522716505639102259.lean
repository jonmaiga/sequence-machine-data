import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*(n-(2*n)%4/3)` -/
theorem A047225.P14522716505639102259.correct : A047225.P14522716505639102259.Spec := by
  show ∀ n, P14522716505639102259.a n = (A047225 (n + 1) : ℚ)
  intro n
  have hb0 : A047225.P18263311134364995427.a 0 = 0 := by
    unfold A047225.P18263311134364995427.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 1] : List ℕ).length by decide)]
    simp
  have hb1 : A047225.P18263311134364995427.a 1 = 1 := by
    unfold A047225.P18263311134364995427.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 1] : List ℕ).length by decide)]
    simp
  have hrec : ∀ m, 2 ≤ m → A047225.P18263311134364995427.a m =
      A047225.P18263311134364995427.a (m - 2) + 6 := by
    intro m hm
    have hlen : ([0, 1] : List ℕ).length ≤ m := by simpa using hm
    unfold A047225.P18263311134364995427.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show m - 2 < m by omega]
  have hpair : ∀ k, A047225.P18263311134364995427.a (2 * k) = 6 * k ∧
      A047225.P18263311134364995427.a (2 * k + 1) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => simp [hb0, hb1]
    | succ k ih =>
      constructor
      · have e1 : 2 * (k + 1) = 2 * k + 2 := by omega
        have e2 : (2 * k + 2) - 2 = 2 * k := by omega
        rw [e1, hrec (2 * k + 2) (by omega), e2, ih.1]
        omega
      · have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        have e2 : (2 * k + 3) - 2 = 2 * k + 1 := by omega
        rw [e1, hrec (2 * k + 3) (by omega), e2, ih.2]
        omega
  have hA : (A047225 (n + 1) : ℚ) = (A047225.P18263311134364995427.a n : ℚ) := by
    simp [A047225]
  have hL : P14522716505639102259.a n =
      3 * ((n : ℚ) - ((2 * n % 4 : ℕ) : ℚ) / 3) := by
    simp [P14522716505639102259.a]
  rw [hL, hA]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    rw [hn, (hpair k).1, show 2 * (2 * k) % 4 = 0 by omega]
    push_cast
    ring
  · have hn : n = 2 * k + 1 := by omega
    rw [hn, (hpair k).2, show 2 * (2 * k + 1) % 4 = 2 by omega]
    push_cast
    ring
