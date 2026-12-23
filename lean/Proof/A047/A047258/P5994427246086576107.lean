import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(xor(2*n, -((2*n)%3)))` -/
theorem A047258.P5994427246086576107.correct : A047258.P5994427246086576107.Spec := by
  intro n
  have hb0 : ∀ k : ℕ, (2 * k) % 3 = 0 → P5994427246086576107.a k = ((2 * k : ℕ) : ℤ) := by
    intro k hk
    have hxcast : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by simp
    have hxor : Int.xor ((2 * k : ℕ) : ℤ) (0 : ℤ) = ((2 * k : ℕ) : ℤ) := by
      show (((2 * k) ^^^ 0 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ)
      simp
    simp only [P5994427246086576107.a, SequenceMachineLib.memo_apply, hk, Nat.cast_zero, neg_zero]
    rw [hxcast, hxor]
    simp
  have hb1 : ∀ k : ℕ, (2 * k) % 3 = 1 → P5994427246086576107.a k = ((2 * k : ℕ) : ℤ) + 1 := by
    intro k hk
    have hxcast : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by simp
    have hxor : Int.xor ((2 * k : ℕ) : ℤ) (-1) = Int.negSucc (2 * k) := by
      show Int.negSucc ((2 * k) ^^^ 0) = Int.negSucc (2 * k)
      simp
    simp only [P5994427246086576107.a, SequenceMachineLib.memo_apply, hk, Nat.cast_one, Nat.cast_ofNat]
    rw [hxcast, hxor]
    simp only [Int.abs_eq_natAbs, Int.natAbs_negSucc]
    push_cast
    ring
  have hb2 : ∀ k : ℕ, (2 * k) % 3 = 2 → P5994427246086576107.a k = ((2 * k : ℕ) : ℤ) + 2 := by
    intro k hk
    have hxcast : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by simp
    have heven : Even (2 * k) := ⟨k, by ring⟩
    have hnat : (2 * k) ^^^ 1 = 2 * k + 1 := by
      first
        | omega
        | exact Nat.even_xor_one heven
        | exact heven.xor_one
        | simp [heven]
    have hxor : Int.xor ((2 * k : ℕ) : ℤ) (-2) = Int.negSucc (2 * k + 1) := by
      show Int.negSucc ((2 * k) ^^^ 1) = Int.negSucc (2 * k + 1)
      rw [hnat]
    simp only [P5994427246086576107.a, SequenceMachineLib.memo_apply, hk, Nat.cast_one, Nat.cast_ofNat]
    rw [hxcast, hxor]
    simp only [Int.abs_eq_natAbs, Int.natAbs_negSucc]
    push_cast
    ring
  have hr0 : P9073791806533743364.a 0 = 0 := by
    have hlen0 : (0 : ℕ) < ([(0 : ℤ), 4, 5, 6].length) := by decide
    simp only [P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen0]
    simp
  have hr1 : P9073791806533743364.a 1 = 4 := by
    have hlen1 : (1 : ℕ) < ([(0 : ℤ), 4, 5, 6].length) := by decide
    simp only [P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen1]
    simp
  have hr2 : P9073791806533743364.a 2 = 5 := by
    have hlen2 : (2 : ℕ) < ([(0 : ℤ), 4, 5, 6].length) := by decide
    simp only [P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen2]
    simp
  have hr3 : P9073791806533743364.a 3 = 6 := by
    have hlen3 : (3 : ℕ) < ([(0 : ℤ), 4, 5, 6].length) := by decide
    simp only [P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen3]
    simp
  have hrstep : ∀ n : ℕ, P9073791806533743364.a (n + 4) = P9073791806533743364.a (n + 3) + P9073791806533743364.a (n + 1) - P9073791806533743364.a n := by
    intro n
    have hlen : ([(0 : ℤ), 4, 5, 6].length ≤ n + 4) := by
      simp only [List.length_cons, List.length_nil]
      omega
    simp only [P9073791806533743364.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    simp only [show n + 4 - 1 = n + 3 by omega, show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega, if_pos (show n + 3 < n + 4 by omega), if_pos (show n + 1 < n + 4 by omega), if_pos (show n < n + 4 by omega)]
  have hb_0 : P5994427246086576107.a 0 = 0 := by
    rw [hb0 0 (by decide)]
    norm_num
  have hb_1 : P5994427246086576107.a 1 = 4 := by
    rw [hb2 1 (by decide)]
    norm_num
  have hb_2 : P5994427246086576107.a 2 = 5 := by
    rw [hb1 2 (by decide)]
    norm_num
  have hb_3 : P5994427246086576107.a 3 = 6 := by
    rw [hb0 3 (by decide)]
    norm_num
  have key : ∀ n : ℕ, P9073791806533743364.a n = P5994427246086576107.a n ∧ P9073791806533743364.a (n + 1) = P5994427246086576107.a (n + 1) ∧ P9073791806533743364.a (n + 2) = P5994427246086576107.a (n + 2) ∧ P9073791806533743364.a (n + 3) = P5994427246086576107.a (n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨hr0.trans hb_0.symm, hr1.trans hb_1.symm, hr2.trans hb_2.symm, hr3.trans hb_3.symm⟩
    | succ n ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      refine ⟨ih1, ih2, ih3, ?_⟩
      show P9073791806533743364.a (n + 4) = P5994427246086576107.a (n + 4)
      rw [hrstep n, ih3, ih1, ih0]
      have hcase : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hcase with h | h | h
      · have hn0 : (2 * n) % 3 = 0 := by omega
        have hn1 : (2 * (n + 1)) % 3 = 2 := by omega
        have hn3 : (2 * (n + 3)) % 3 = 0 := by omega
        have hn4 : (2 * (n + 4)) % 3 = 2 := by omega
        rw [hb0 n hn0, hb2 (n + 1) hn1, hb0 (n + 3) hn3, hb2 (n + 4) hn4]
        push_cast
        ring
      · have hn0 : (2 * n) % 3 = 2 := by omega
        have hn1 : (2 * (n + 1)) % 3 = 1 := by omega
        have hn3 : (2 * (n + 3)) % 3 = 2 := by omega
        have hn4 : (2 * (n + 4)) % 3 = 1 := by omega
        rw [hb2 n hn0, hb1 (n + 1) hn1, hb2 (n + 3) hn3, hb1 (n + 4) hn4]
        push_cast
        ring
      · have hn0 : (2 * n) % 3 = 1 := by omega
        have hn1 : (2 * (n + 1)) % 3 = 0 := by omega
        have hn3 : (2 * (n + 3)) % 3 = 1 := by omega
        have hn4 : (2 * (n + 4)) % 3 = 0 := by omega
        rw [hb1 n hn0, hb0 (n + 1) hn1, hb1 (n + 3) hn3, hb0 (n + 4) hn4]
        push_cast
        ring
  have hn := (key n).1
  simp only [A047258, Nat.add_sub_cancel]
  exact hn.symm
