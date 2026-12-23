import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*n+1-or(2, n)/4)` -/
theorem A047325.P13748855824027528474.correct : A047325.P13748855824027528474.Spec := by
  intro n
  have hlor0 : ∀ k : ℕ, Nat.lor 2 (4 * k) = 4 * k + 2 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have h2 : (2 : ℕ) % 2 = 0 := rfl
        have h4 : (4 * k) % 2 = 0 := by omega
        have h42 : (4 * k + 2) % 2 = 0 := by omega
        simp [Nat.testBit_zero, h2, h4, h42]
    | succ i =>
        cases i with
        | zero =>
            have hd1 : (2 : ℕ) / 2 = 1 := rfl
            have hd2 : (4 * k) / 2 = 2 * k := by omega
            have hd3 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
            have hp : (2 * k + 1) % 2 = 1 := by omega
            simp only [Nat.testBit_succ, hd1, hd2, hd3]
            simp [Nat.testBit_zero, hp]
        | succ j =>
            have hd1 : (2 : ℕ) / 2 / 2 = 0 := rfl
            have hd2 : (4 * k) / 2 / 2 = k := by omega
            have hd3 : (4 * k + 2) / 2 / 2 = k := by omega
            simp only [Nat.testBit_succ, hd1, hd2, hd3]
            simp
  have hlor1 : ∀ k : ℕ, Nat.lor 2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 1)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have h2 : (2 : ℕ) % 2 = 0 := rfl
        have h41 : (4 * k + 1) % 2 = 1 := by omega
        have h43 : (4 * k + 3) % 2 = 1 := by omega
        simp [Nat.testBit_zero, h2, h41, h43]
    | succ i =>
        cases i with
        | zero =>
            have hd1 : (2 : ℕ) / 2 = 1 := rfl
            have hd2 : (4 * k + 1) / 2 = 2 * k := by omega
            have hd3 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
            have hp : (2 * k + 1) % 2 = 1 := by omega
            simp only [Nat.testBit_succ, hd1, hd2, hd3]
            simp [Nat.testBit_zero, hp]
        | succ j =>
            have hd1 : (2 : ℕ) / 2 / 2 = 0 := rfl
            have hd2 : (4 * k + 1) / 2 / 2 = k := by omega
            have hd3 : (4 * k + 3) / 2 / 2 = k := by omega
            simp only [Nat.testBit_succ, hd1, hd2, hd3]
            simp
  have hlor2 : ∀ k : ℕ, Nat.lor 2 (4 * k + 2) = 4 * k + 2 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 2)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have h2 : (2 : ℕ) % 2 = 0 := rfl
        have h42 : (4 * k + 2) % 2 = 0 := by omega
        simp [Nat.testBit_zero, h2, h42]
    | succ i =>
        cases i with
        | zero =>
            have hd1 : (2 : ℕ) / 2 = 1 := rfl
            have hd2 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
            have hp : (2 * k + 1) % 2 = 1 := by omega
            simp only [Nat.testBit_succ, hd1, hd2]
            simp [Nat.testBit_zero, hp]
        | succ j =>
            have hd1 : (2 : ℕ) / 2 / 2 = 0 := rfl
            have hd2 : (4 * k + 2) / 2 / 2 = k := by omega
            simp only [Nat.testBit_succ, hd1, hd2]
            simp
  have hlor3 : ∀ k : ℕ, Nat.lor 2 (4 * k + 3) = 4 * k + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 3)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have h2 : (2 : ℕ) % 2 = 0 := rfl
        have h43 : (4 * k + 3) % 2 = 1 := by omega
        simp [Nat.testBit_zero, h2, h43]
    | succ i =>
        cases i with
        | zero =>
            have hd1 : (2 : ℕ) / 2 = 1 := rfl
            have hd2 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
            have hp : (2 * k + 1) % 2 = 1 := by omega
            simp only [Nat.testBit_succ, hd1, hd2]
            simp [Nat.testBit_zero, hp]
        | succ j =>
            have hd1 : (2 : ℕ) / 2 / 2 = 0 := rfl
            have hd2 : (4 * k + 3) / 2 / 2 = k := by omega
            simp only [Nat.testBit_succ, hd1, hd2]
            simp
  have hround : ∀ (m : ℤ) (t : ℚ), (-1 / 2 : ℚ) ≤ t → t < 1 / 2 →
      (0 : ℚ) ≤ (m : ℚ) + t → SequenceMachineLib.roundAway ((m : ℚ) + t) = m := by
    intro m t ht1 ht2 harg
    unfold SequenceMachineLib.roundAway
    rw [if_pos harg]
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  have hform0 : ∀ k : ℕ, P13748855824027528474.a (4 * k) = 7 * (k : ℤ) + 1 := by
    intro k
    have harg : (0 : ℚ) ≤ ((7 * (k : ℤ) + 1 : ℤ) : ℚ) + (-1 / 2 : ℚ) := by
      have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
      push_cast
      linarith
    have hr := hround (7 * (k : ℤ) + 1) (-1 / 2 : ℚ) (by norm_num) (by norm_num) harg
    push_cast at hr
    simp only [P13748855824027528474.a, SequenceMachineLib.memo_apply]
    rw [hlor0 k, ← hr]
    congr 1
    push_cast
    ring
  have hform1 : ∀ k : ℕ, P13748855824027528474.a (4 * k + 1) = 7 * (k : ℤ) + 2 := by
    intro k
    have harg : (0 : ℚ) ≤ ((7 * (k : ℤ) + 2 : ℤ) : ℚ) + (1 / 4 : ℚ) := by
      have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
      push_cast
      linarith
    have hr := hround (7 * (k : ℤ) + 2) (1 / 4 : ℚ) (by norm_num) (by norm_num) harg
    push_cast at hr
    simp only [P13748855824027528474.a, SequenceMachineLib.memo_apply]
    rw [hlor1 k, ← hr]
    congr 1
    push_cast
    ring
  have hform2 : ∀ k : ℕ, P13748855824027528474.a (4 * k + 2) = 7 * (k : ℤ) + 5 := by
    intro k
    have harg : (0 : ℚ) ≤ ((7 * (k : ℤ) + 5 : ℤ) : ℚ) + (-1 / 2 : ℚ) := by
      have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
      push_cast
      linarith
    have hr := hround (7 * (k : ℤ) + 5) (-1 / 2 : ℚ) (by norm_num) (by norm_num) harg
    push_cast at hr
    simp only [P13748855824027528474.a, SequenceMachineLib.memo_apply]
    rw [hlor2 k, ← hr]
    congr 1
    push_cast
    ring
  have hform3 : ∀ k : ℕ, P13748855824027528474.a (4 * k + 3) = 7 * (k : ℤ) + 6 := by
    intro k
    have harg : (0 : ℚ) ≤ ((7 * (k : ℤ) + 6 : ℤ) : ℚ) + (1 / 4 : ℚ) := by
      have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
      push_cast
      linarith
    have hr := hround (7 * (k : ℤ) + 6) (1 / 4 : ℚ) (by norm_num) (by norm_num) harg
    push_cast at hr
    simp only [P13748855824027528474.a, SequenceMachineLib.memo_apply]
    rw [hlor3 k, ← hr]
    congr 1
    push_cast
    ring
  have hl0 : P13748855824027528474.a 0 = 1 := by simpa using hform0 0
  have hl1 : P13748855824027528474.a 1 = 2 := by simpa using hform1 0
  have hl2 : P13748855824027528474.a 2 = 5 := by simpa using hform2 0
  have hl3 : P13748855824027528474.a 3 = 6 := by simpa using hform3 0
  have hl4 : P13748855824027528474.a 4 = 8 := by simpa using hform0 1
  have hr0 : P15002469086086084953.a 0 = 1 := by
    show SequenceMachineLib.rec [1, 2, 5, 6, 8] _ 0 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hr1 : P15002469086086084953.a 1 = 2 := by
    show SequenceMachineLib.rec [1, 2, 5, 6, 8] _ 1 = 2
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hr2 : P15002469086086084953.a 2 = 5 := by
    show SequenceMachineLib.rec [1, 2, 5, 6, 8] _ 2 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hr3 : P15002469086086084953.a 3 = 6 := by
    show SequenceMachineLib.rec [1, 2, 5, 6, 8] _ 3 = 6
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hr4 : P15002469086086084953.a 4 = 8 := by
    show SequenceMachineLib.rec [1, 2, 5, 6, 8] _ 4 = 8
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have key : ∀ n, P13748855824027528474.a n = P15002469086086084953.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        by_cases hn : n < 5
        · interval_cases n
          · rw [hl0, hr0]
          · rw [hl1, hr1]
          · rw [hl2, hr2]
          · rw [hl3, hr3]
          · rw [hl4, hr4]
        · push_neg at hn
          have hrec : P15002469086086084953.a n =
              P15002469086086084953.a (n - 1) + P15002469086086084953.a (n - 4) -
                P15002469086086084953.a (n - 5) := by
            have hlen : ([1, 2, 5, 6, 8] : List ℤ).length ≤ n := by
              simp
              omega
            simp only [P15002469086086084953.a]
            rw [SequenceMachineLib.rec_of_le _ _ hlen]
            simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
          rw [hrec, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
          obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
            ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
          interval_cases r
          · simp only [add_zero] at hn ⊢
            have hk2 : 2 ≤ k := by omega
            have e1 : 4 * k - 1 = 4 * (k - 1) + 3 := by omega
            have e4 : 4 * k - 4 = 4 * (k - 1) := by omega
            have e5 : 4 * k - 5 = 4 * (k - 2) + 3 := by omega
            have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
              rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ k)]
              simp
            have hk2' : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
              rw [Nat.cast_sub (by omega : (2 : ℕ) ≤ k)]
              simp
            rw [e1, e4, e5, hform0 k, hform3 (k - 1), hform0 (k - 1), hform3 (k - 2), hk1, hk2']
            ring
          · have hk1le : 1 ≤ k := by omega
            have e1 : 4 * k + 1 - 1 = 4 * k := by omega
            have e4 : 4 * k + 1 - 4 = 4 * (k - 1) + 1 := by omega
            have e5 : 4 * k + 1 - 5 = 4 * (k - 1) := by omega
            have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
              rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ k)]
              simp
            rw [e1, e4, e5, hform1 k, hform0 k, hform1 (k - 1), hform0 (k - 1), hk1]
            ring
          · have hk1le : 1 ≤ k := by omega
            have e1 : 4 * k + 2 - 1 = 4 * k + 1 := by omega
            have e4 : 4 * k + 2 - 4 = 4 * (k - 1) + 2 := by omega
            have e5 : 4 * k + 2 - 5 = 4 * (k - 1) + 1 := by omega
            have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
              rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ k)]
              simp
            rw [e1, e4, e5, hform2 k, hform1 k, hform2 (k - 1), hform1 (k - 1), hk1]
            ring
          · have hk1le : 1 ≤ k := by omega
            have e1 : 4 * k + 3 - 1 = 4 * k + 2 := by omega
            have e4 : 4 * k + 3 - 4 = 4 * (k - 1) + 3 := by omega
            have e5 : 4 * k + 3 - 5 = 4 * (k - 1) + 2 := by omega
            have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
              rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ k)]
              simp
            rw [e1, e4, e5, hform3 k, hform2 k, hform3 (k - 1), hform2 (k - 1), hk1]
            ring
  simp only [A047325, Nat.add_sub_cancel]
  exact key n
