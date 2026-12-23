import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(xor(1, 5*n)/2)` -/
theorem A047216.P12692182802536457823.correct : A047216.P12692182802536457823.Spec := by
  intro n
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor]
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k) / 2 = k by omega]
      have ht2 : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hx_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor]
      omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
      have ht2 : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k) / 2 = k by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hb0 : P8081485729369326129.a 0 = 1 := by
    unfold P8081485729369326129.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb_step : ∀ n : ℕ, 1 ≤ n →
      P8081485729369326129.a n =
        (5 * (n + 1) : ℤ) - P8081485729369326129.a (n - 1) - 7 := by
    intro n hn
    unfold P8081485729369326129.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega]
  have hb1 : P8081485729369326129.a 1 = 2 := by
    have h := hb_step 1 (by norm_num)
    rw [show (1 : ℕ) - 1 = 0 by norm_num, hb0] at h
    norm_num at h
    exact h
  have hc_even : ∀ k : ℕ, P12692182802536457823.a (2 * k) = 5 * (k : ℤ) + 1 := by
    intro k
    have hx : Nat.xor 1 (5 * (2 * k)) = 10 * k + 1 := by
      have e : 5 * (2 * k) = 2 * (5 * k) := by ring
      rw [e, hx_even (5 * k)]
      ring
    simp only [P12692182802536457823.a, SequenceMachineLib.memo_apply]
    rw [hx]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hc_odd : ∀ k : ℕ, P12692182802536457823.a (2 * k + 1) = 5 * (k : ℤ) + 2 := by
    intro k
    have hx : Nat.xor 1 (5 * (2 * k + 1)) = 10 * k + 4 := by
      have e : 5 * (2 * k + 1) = 2 * (5 * k + 2) + 1 := by ring
      rw [e, hx_odd (5 * k + 2)]
      ring
    simp only [P12692182802536457823.a, SequenceMachineLib.memo_apply]
    rw [hx]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hpair : ∀ k : ℕ,
      P8081485729369326129.a (2 * k) = P12692182802536457823.a (2 * k) ∧
      P8081485729369326129.a (2 * k + 1) = P12692182802536457823.a (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa [hb0] using (hc_even 0).symm
      · simpa [hb1] using (hc_odd 0).symm
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P8081485729369326129.a (2 * (k + 1)) =
          P12692182802536457823.a (2 * (k + 1)) := by
        have hs := hb_step (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih1, hc_odd k] at hs
        rw [hs, hc_even (k + 1)]
        push_cast
        ring
      have hodd : P8081485729369326129.a (2 * (k + 1) + 1) =
          P12692182802536457823.a (2 * (k + 1) + 1) := by
        have hs := hb_step (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, heven, hc_even (k + 1)] at hs
        rw [hs, hc_odd (k + 1)]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  show P12692182802536457823.a n = P8081485729369326129.a n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    exact (hpair k).1.symm
  · subst hk
    exact (hpair k).2.symm
