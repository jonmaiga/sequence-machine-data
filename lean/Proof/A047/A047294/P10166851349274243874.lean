import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((or(1, 7*n)+3)/4)` -/
theorem A047294.P10166851349274243874.correct : A047294.P10166851349274243874.Spec := by
  have hlor_even : ∀ t : ℕ, Nat.lor 1 (2 * t) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * t)).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * t) / 2 = t := by omega
        have h2 : (2 * t + 1) / 2 = t := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor_odd : ∀ t : ℕ, Nat.lor 1 (2 * t + 1) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * t + 1)).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp only [Nat.testBit_zero, show (1 : ℕ) % 2 = 1 from rfl,
          show (2 * t + 1) % 2 = 1 by omega]
        simp
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * t + 1) / 2 = t := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hb4 : ∀ m : ℕ, 4 * P10166851349274243874.a m =
      7 * (m : ℤ) + (if m % 4 = 0 then (4 : ℤ) else ((m % 4 : ℕ) : ℤ)) := by
    intro m
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ m = 4 * q + r := by
      refine ⟨m / 4, m % 4, Nat.mod_lt _ (show 0 < 4 by norm_num), ?_⟩
      omega
    interval_cases r
    · have hl : Nat.lor 1 (7 * (4 * q)) = 7 * (4 * q) + 1 := by
        have h1 : 7 * (4 * q) = 2 * (14 * q) := by ring
        rw [h1, hlor_even]
      have hfloor : ⌊(Nat.lor 1 (7 * (4 * q)) + 3 : ℚ) / 4⌋ = 7 * (q : ℤ) + 1 := by
        rw [hl, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      simp only [P10166851349274243874.a, SequenceMachineLib.memo_apply, add_zero]
      rw [hfloor, if_pos (show (4 * q) % 4 = 0 by omega)]
      push_cast
      ring
    · have hl : Nat.lor 1 (7 * (4 * q + 1)) = 7 * (4 * q + 1) := by
        have h1 : 7 * (4 * q + 1) = 2 * (14 * q + 3) + 1 := by ring
        rw [h1, hlor_odd]
      have hfloor : ⌊(Nat.lor 1 (7 * (4 * q + 1)) + 3 : ℚ) / 4⌋ = 7 * (q : ℤ) + 2 := by
        rw [hl, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      simp only [P10166851349274243874.a, SequenceMachineLib.memo_apply]
      rw [hfloor, if_neg (show ¬ (4 * q + 1) % 4 = 0 by omega),
        show (4 * q + 1) % 4 = 1 by omega]
      push_cast
      ring
    · have hl : Nat.lor 1 (7 * (4 * q + 2)) = 7 * (4 * q + 2) + 1 := by
        have h1 : 7 * (4 * q + 2) = 2 * (14 * q + 7) := by ring
        rw [h1, hlor_even]
      have hfloor : ⌊(Nat.lor 1 (7 * (4 * q + 2)) + 3 : ℚ) / 4⌋ = 7 * (q : ℤ) + 4 := by
        rw [hl, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      simp only [P10166851349274243874.a, SequenceMachineLib.memo_apply]
      rw [hfloor, if_neg (show ¬ (4 * q + 2) % 4 = 0 by omega),
        show (4 * q + 2) % 4 = 2 by omega]
      push_cast
      ring
    · have hl : Nat.lor 1 (7 * (4 * q + 3)) = 7 * (4 * q + 3) := by
        have h1 : 7 * (4 * q + 3) = 2 * (14 * q + 10) + 1 := by ring
        rw [h1, hlor_odd]
      have hfloor : ⌊(Nat.lor 1 (7 * (4 * q + 3)) + 3 : ℚ) / 4⌋ = 7 * (q : ℤ) + 6 := by
        rw [hl, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      simp only [P10166851349274243874.a, SequenceMachineLib.memo_apply]
      rw [hfloor, if_neg (show ¬ (4 * q + 3) % 4 = 0 by omega),
        show (4 * q + 3) % 4 = 3 by omega]
      push_cast
      ring
  have hmain : ∀ n : ℕ, P7003508793639367296.a n = P10166851349274243874.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n
        · have hc : P7003508793639367296.a 0 = 1 := by
            simp only [P7003508793639367296.a]
            rw [SequenceMachineLib.rec_of_lt _ _
              (show (0 : ℕ) < ([(1 : ℤ), 2, 4, 6, 8]).length by decide)]; simp
          have hb := hb4 0
          rw [hc]
          norm_num at hb
          linarith
        · have hc : P7003508793639367296.a 1 = 2 := by
            simp only [P7003508793639367296.a]
            rw [SequenceMachineLib.rec_of_lt _ _
              (show (1 : ℕ) < ([(1 : ℤ), 2, 4, 6, 8]).length by decide)]; simp
          have hb := hb4 1
          rw [hc]
          norm_num at hb
          linarith
        · have hc : P7003508793639367296.a 2 = 4 := by
            simp only [P7003508793639367296.a]
            rw [SequenceMachineLib.rec_of_lt _ _
              (show (2 : ℕ) < ([(1 : ℤ), 2, 4, 6, 8]).length by decide)]; simp
          have hb := hb4 2
          rw [hc]
          norm_num at hb
          linarith
        · have hc : P7003508793639367296.a 3 = 6 := by
            simp only [P7003508793639367296.a]
            rw [SequenceMachineLib.rec_of_lt _ _
              (show (3 : ℕ) < ([(1 : ℤ), 2, 4, 6, 8]).length by decide)]; simp
          have hb := hb4 3
          rw [hc]
          norm_num at hb
          linarith
        · have hc : P7003508793639367296.a 4 = 8 := by
            simp only [P7003508793639367296.a]
            rw [SequenceMachineLib.rec_of_lt _ _
              (show (4 : ℕ) < ([(1 : ℤ), 2, 4, 6, 8]).length by decide)]; simp
          have hb := hb4 4
          rw [hc]
          norm_num at hb
          linarith
      · have hn5 : 5 ≤ n := by omega
        have hlen : ([(1 : ℤ), 2, 4, 6, 8]).length ≤ n := by
          show 5 ≤ n
          omega
        have hstep : P7003508793639367296.a n =
            P7003508793639367296.a (n - 1) + P7003508793639367296.a (n - 4) -
              P7003508793639367296.a (n - 5) := by
          simp only [P7003508793639367296.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          dsimp only
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
            if_pos (show n - 5 < n by omega)]
        rw [hstep, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
        have hb_n := hb4 n
        have hb_n1 := hb4 (n - 1)
        have hb_n4 := hb4 (n - 4)
        have hb_n5 := hb4 (n - 5)
        have hm4 : (n - 4) % 4 = n % 4 := by omega
        have hm5 : (n - 5) % 4 = (n - 1) % 4 := by omega
        rw [hm4] at hb_n4
        rw [hm5] at hb_n5
        have hc1 : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ n by omega)]
          simp
        have hc4 : (((n - 4 : ℕ)) : ℤ) = (n : ℤ) - 4 := by
          rw [Nat.cast_sub (show 4 ≤ n by omega)]
          simp
        have hc5 : (((n - 5 : ℕ)) : ℤ) = (n : ℤ) - 5 := by
          rw [Nat.cast_sub (show 5 ≤ n by omega)]
          simp
        rw [hc1] at hb_n1
        rw [hc4] at hb_n4
        rw [hc5] at hb_n5
        linarith
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [A047294, hn1]
  rw [hmain n]
