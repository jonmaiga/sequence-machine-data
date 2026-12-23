import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(1, 7*n)/4)+1` -/
theorem A047331.P13858801408924600858.correct : A047331.P13858801408924600858.Spec := by
  intro n
  have hceil7 : ∀ x : ℚ, ⌈x + ((7 : ℤ) : ℚ)⌉ = ⌈x⌉ + 7 := by
    intro x
    have hx := Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = ⌈x⌉)
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [hx.1, hx.2]
  have hxor : ∀ m : ℕ, Nat.xor 1 m = if m % 2 = 0 then m + 1 else m - 1 := by
    intro m
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_xor, hm] <;> omega
      | succ i =>
        have ht1 : Nat.testBit 1 (i + 1) = false := by
          simp [Nat.testBit_succ]
        have htm : Nat.testBit m (i + 1) = Nat.testBit (m / 2) i := by
          rw [Nat.testBit_succ]
        have ht2 : Nat.testBit (m + 1) (i + 1) = Nat.testBit (m / 2) i := by
          rw [Nat.testBit_succ, show (m + 1) / 2 = m / 2 by omega]
        simp [Nat.testBit_xor, ht1, htm, ht2]
    · rw [if_neg hm]
      have hm1 : m % 2 = 1 := by omega
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_xor, hm1] <;> omega
      | succ i =>
        have ht1 : Nat.testBit 1 (i + 1) = false := by
          simp [Nat.testBit_succ]
        have htm : Nat.testBit m (i + 1) = Nat.testBit (m / 2) i := by
          rw [Nat.testBit_succ]
        have ht2 : Nat.testBit (m - 1) (i + 1) = Nat.testBit (m / 2) i := by
          rw [Nat.testBit_succ, show (m - 1) / 2 = m / 2 by omega]
        simp [Nat.testBit_xor, ht1, htm, ht2]
  have hper : ∀ t : ℕ, P13858801408924600858.a (t + 4) = P13858801408924600858.a t + 7 := by
    intro t
    have hp : (7 * (t + 4)) % 2 = (7 * t) % 2 := by omega
    have hX : Nat.xor 1 (7 * (t + 4)) = Nat.xor 1 (7 * t) + 28 := by
      rw [hxor, hxor, hp]
      split_ifs <;> omega
    have hrat : ((Nat.xor 1 (7 * (t + 4)) : ℚ) / 4) =
        ((Nat.xor 1 (7 * t) : ℚ) / 4) + ((7 : ℤ) : ℚ) := by
      rw [hX]
      push_cast
      ring
    simp only [P13858801408924600858.a, SequenceMachineLib.memo_apply]
    rw [hrat, hceil7]
    ring
  have hmain : ∀ n : ℕ, P13858801408924600858.a n = P11004458046640556631.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;>
          simp only [P13858801408924600858.a, P11004458046640556631.a,
            SequenceMachineLib.memo_apply] <;>
          rw [SequenceMachineLib.rec_of_lt _ _ (by norm_num)] <;>
          norm_num [hxor]
      · have hn5 : 5 ≤ n := by omega
        have hFn : P13858801408924600858.a n =
            P13858801408924600858.a (n - 4) + 7 := by
          have h := hper (n - 4)
          rw [show n - 4 + 4 = n by omega] at h
          exact h
        have hFn1 : P13858801408924600858.a (n - 1) =
            P13858801408924600858.a (n - 5) + 7 := by
          have h := hper (n - 5)
          rw [show n - 5 + 4 = n - 1 by omega] at h
          exact h
        have hF : P13858801408924600858.a n =
            P13858801408924600858.a (n - 1) + P13858801408924600858.a (n - 4) -
              P13858801408924600858.a (n - 5) := by omega
        have hB : P11004458046640556631.a n =
            P11004458046640556631.a (n - 1) + P11004458046640556631.a (n - 4) -
              P11004458046640556631.a (n - 5) := by
          have h := SequenceMachineLib.rec_of_le ([2, 3, 5, 6, 9] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn5)
          simpa [P11004458046640556631.a, show n - 1 < n by omega,
            show n - 4 < n by omega, show n - 5 < n by omega] using h
        rw [hF, hB, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
  rw [hmain n]
  simp [A047331]
