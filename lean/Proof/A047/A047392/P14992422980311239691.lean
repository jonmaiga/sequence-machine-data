import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*n-or(1, n+1)/4)` -/
theorem A047392.P14992422980311239691.correct : A047392.P14992422980311239691.Spec := by
  intro n
  have hfloor : ∀ z : ℤ, ∀ t : ℚ, 0 ≤ t → t < 1 → ⌊(z : ℚ) + t⌋ = z := by
    intro z t ht0 ht1
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hround14 : ∀ z : ℤ, SequenceMachineLib.roundAway ((z : ℚ) + 1 / 4) = z := by
    intro z
    unfold SequenceMachineLib.roundAway
    by_cases hz : 0 ≤ z
    · have hzq : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
      have hpos : 0 ≤ (z : ℚ) + 1 / 4 := by linarith
      have e : ((z : ℚ) + 1 / 4) + 1 / 2 = (z : ℚ) + 3 / 4 := by ring
      rw [if_pos hpos, e, hfloor z (3 / 4) (by norm_num) (by norm_num)]
    · have hz1 : z ≤ -1 := by omega
      have hzq : (z : ℚ) ≤ -1 := by exact_mod_cast hz1
      have hneg : ¬ 0 ≤ (z : ℚ) + 1 / 4 := by linarith
      have e : -((z : ℚ) + 1 / 4) + 1 / 2 = ((-z : ℤ) : ℚ) + 1 / 4 := by
        push_cast
        ring
      rw [if_neg hneg, e, hfloor (-z) (1 / 4) (by norm_num) (by norm_num)]
      simp
  have hround34 : ∀ z : ℤ, SequenceMachineLib.roundAway ((z : ℚ) + 3 / 4) = z + 1 := by
    intro z
    unfold SequenceMachineLib.roundAway
    by_cases hz : 0 ≤ z
    · have hzq : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
      have hpos : 0 ≤ (z : ℚ) + 3 / 4 := by linarith
      have e : ((z : ℚ) + 3 / 4) + 1 / 2 = (((z + 1 : ℤ)) : ℚ) + 1 / 4 := by
        push_cast
        ring
      rw [if_pos hpos, e, hfloor (z + 1) (1 / 4) (by norm_num) (by norm_num)]
    · have hz1 : z ≤ -1 := by omega
      have hzq : (z : ℚ) ≤ -1 := by exact_mod_cast hz1
      have hneg : ¬ 0 ≤ (z : ℚ) + 3 / 4 := by linarith
      have e : -((z : ℚ) + 3 / 4) + 1 / 2 = (((-z - 1 : ℤ)) : ℚ) + 3 / 4 := by
        push_cast
        ring
      rw [if_neg hneg, e, hfloor (-z - 1) (3 / 4) (by norm_num) (by norm_num)]
      ring
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  obtain ⟨k, r, hn, hr⟩ : ∃ k r, n = 4 * k + r ∧ r < 4 := by
    refine ⟨n / 4, n % 4, by omega, by omega⟩
  simp only [P14992422980311239691.a, A047392,
    P7919398381241261674.a, SequenceMachineLib.memo_apply]
  have hnm : n + 1 - 1 = n := by omega
  rw [hnm]
  interval_cases r
  · have hl : Nat.lor 1 (n + 1) = 4 * k + 1 := by
      have e : n + 1 = 2 * (2 * k) + 1 := by
        rw [hn]
        ring
      rw [e, hlor_odd]
      ring
    have hrnd : SequenceMachineLib.roundAway
        (2 * (n : ℚ) - (Nat.lor 1 (n + 1) : ℚ) / 4) =
        (7 * (k : ℤ) - 1) + 1 := by
      rw [hl]
      have hx : 2 * (n : ℚ) - (((4 * k + 1 : ℕ)) : ℚ) / 4 =
          (((7 * (k : ℤ) - 1 : ℤ)) : ℚ) + 3 / 4 := by
        rw [hn]
        push_cast
        ring
      rw [hx, hround34]
    have hf : ⌊3 * (n : ℚ) / 4⌋ = 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff, hn]
      push_cast
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by positivity
      constructor <;> linarith
    rw [hrnd, hf]
    omega
  · have hl : Nat.lor 1 (n + 1) = 4 * k + 3 := by
      have e : n + 1 = 2 * (2 * k + 1) := by
        rw [hn]
        ring
      rw [e, hlor_even]
      ring
    have hrnd : SequenceMachineLib.roundAway
        (2 * (n : ℚ) - (Nat.lor 1 (n + 1) : ℚ) / 4) =
        7 * (k : ℤ) + 1 := by
      rw [hl]
      have hx : 2 * (n : ℚ) - (((4 * k + 3 : ℕ)) : ℚ) / 4 =
          (((7 * (k : ℤ) + 1 : ℤ)) : ℚ) + 1 / 4 := by
        rw [hn]
        push_cast
        ring
      rw [hx, hround14]
    have hf : ⌊3 * (n : ℚ) / 4⌋ = 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff, hn]
      push_cast
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by positivity
      constructor <;> linarith
    rw [hrnd, hf]
    omega
  · have hl : Nat.lor 1 (n + 1) = 4 * k + 3 := by
      have e : n + 1 = 2 * (2 * k + 1) + 1 := by
        rw [hn]
        ring
      rw [e, hlor_odd]
      ring
    have hrnd : SequenceMachineLib.roundAway
        (2 * (n : ℚ) - (Nat.lor 1 (n + 1) : ℚ) / 4) =
        7 * (k : ℤ) + 3 := by
      rw [hl]
      have hx : 2 * (n : ℚ) - (((4 * k + 3 : ℕ)) : ℚ) / 4 =
          (((7 * (k : ℤ) + 3 : ℤ)) : ℚ) + 1 / 4 := by
        rw [hn]
        push_cast
        ring
      rw [hx, hround14]
    have hf : ⌊3 * (n : ℚ) / 4⌋ = 3 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff, hn]
      push_cast
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by positivity
      constructor <;> linarith
    rw [hrnd, hf]
    omega
  · have hl : Nat.lor 1 (n + 1) = 4 * k + 5 := by
      have e : n + 1 = 2 * (2 * k + 2) := by
        rw [hn]
        ring
      rw [e, hlor_even]
      ring
    have hrnd : SequenceMachineLib.roundAway
        (2 * (n : ℚ) - (Nat.lor 1 (n + 1) : ℚ) / 4) =
        (7 * (k : ℤ) + 4) + 1 := by
      rw [hl]
      have hx : 2 * (n : ℚ) - (((4 * k + 5 : ℕ)) : ℚ) / 4 =
          (((7 * (k : ℤ) + 4 : ℤ)) : ℚ) + 3 / 4 := by
        rw [hn]
        push_cast
        ring
      rw [hx, hround34]
    have hf : ⌊3 * (n : ℚ) / 4⌋ = 3 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff, hn]
      push_cast
      have hkq : (0 : ℚ) ≤ (k : ℚ) := by positivity
      constructor <;> linarith
    rw [hrnd, hf]
    omega
