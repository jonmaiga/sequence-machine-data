import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*and(n, -2)+n` -/
theorem A047225.P7330147650287907400.correct : A047225.P7330147650287907400.Spec := by
  intro n
  have hb0 : P18263311134364995427.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 6) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [0, 1].length by decide)] <;> rfl
  have hb1 : P18263311134364995427.a 1 = 1 := by
    show SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 6) 1 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < [0, 1].length by decide)] <;> rfl
  have hb_rec : ∀ m, 2 ≤ m → P18263311134364995427.a m = P18263311134364995427.a (m - 2) + 6 := by
    intro m hm
    show SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 6) m =
      SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 6) (m - 2) + 6
    rw [SequenceMachineLib.rec_of_le _ _ hm]
    dsimp only
    rw [if_pos (show m - 2 < m by omega)]
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-2) = ((2 * (m / 2) : ℕ) : ℤ) := by
    intro m
    have h1 : Int.land (m : ℤ) (-2) = ((m.ldiff 1 : ℕ) : ℤ) := rfl
    have h2 : m.ldiff 1 = 2 * (m / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp only [Nat.testBit_ldiff]
        simp
      | succ i =>
        show Nat.testBit (m.ldiff 1) (i + 1) = Nat.testBit (2 * (m / 2)) (i + 1)
        have h1bit : Nat.testBit 1 (i + 1) = false := by
          rw [Nat.testBit_succ]
          simp
        have hR : Nat.testBit (2 * (m / 2)) (i + 1) = Nat.testBit m (i + 1) := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have hdiv2 : 2 * (m / 2) / 2 = m / 2 := by omega
          rw [hdiv2]
        rw [Nat.testBit_ldiff, h1bit, hR]
        simp
    rw [h1, h2]
  show 2 * Int.land (n : ℤ) (-2) + (n : ℤ) = ((P18263311134364995427.a n : ℕ) : ℤ)
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
    · rw [hb0, hland]
      norm_num
    · rw [hb1, hland]
      norm_num
    · have IH2 := IH (n - 2) (by omega)
      have hb := hb_rec n hn
      have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
      rw [hb, hland, hdiv]
      rw [hland] at IH2
      push_cast at IH2 ⊢
      omega
