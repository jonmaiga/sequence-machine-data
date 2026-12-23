import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(gcd(5, n)!)]-3` -/
theorem A047337.P3260153529774906109.correct : A047337.P3260153529774906109.Spec := by
  intro n
  have hf : ∀ j, P3260153529774906109.f1 j = if j % 5 = 0 then 3 else 1 := by
    intro j
    by_cases h : j % 5 = 0
    · have hg : Nat.gcd 5 j = 5 := by
        rw [Nat.gcd_rec, h]
        simp
      unfold P3260153529774906109.f1
      simp only [SequenceMachineLib.memo_apply]
      rw [hg, if_pos h]
      decide
    · have hg : Nat.gcd 5 j = 1 := by
        rw [Nat.gcd_rec]
        have hlt : j % 5 < 5 := Nat.mod_lt j (by norm_num)
        have hcases : j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
        rcases hcases with hc | hc | hc | hc <;> rw [hc] <;> decide
      unfold P3260153529774906109.f1
      simp only [SequenceMachineLib.memo_apply]
      rw [hg, if_neg h]
      decide
  have ha_form : ∀ m, P3260153529774906109.a m =
      (m : ℤ) + 2 * ((m / 5 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have hf0 : P3260153529774906109.f1 0 = 3 := by simp [hf 0]
      simp only [P3260153529774906109.a, SequenceMachineLib.memo_apply]
      simp [Finset.sum_range_succ, hf0]
    | succ m ih =>
      have hstep : P3260153529774906109.a (m + 1) =
          P3260153529774906109.a m + ((P3260153529774906109.f1 (m + 1) : ℕ) : ℤ) := by
        simp only [P3260153529774906109.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
        push_cast
        ring
      rw [hstep, ih, hf (m + 1)]
      by_cases h : (m + 1) % 5 = 0
      · rw [if_pos h]
        have hdiv : (m + 1) / 5 = m / 5 + 1 := by omega
        rw [hdiv]
        push_cast
        ring
      · rw [if_neg h]
        have hdiv : (m + 1) / 5 = m / 5 := by omega
        rw [hdiv]
        push_cast
        ring
  have hA : A047337 (n + 1) = P7049335754857642427.a n := by
    simp [A047337]
  have hn_eq : n = 5 * (n / 5) + n % 5 := by
    have h := Nat.mod_add_div n 5
    omega
  have hr_lt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  have hrq : ((n % 5 : ℕ) : ℚ) < 5 := by exact_mod_cast hr_lt
  have hrq0 : (0 : ℚ) ≤ ((n % 5 : ℕ) : ℚ) := by
    exact_mod_cast Nat.zero_le (n % 5)
  have hcast : (n : ℚ) = 5 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ) := by
    exact_mod_cast hn_eq
  have hinner : ⌊(6 * n : ℚ) / 5⌋ = ((6 * (n / 5) + n % 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hcastZ : (((6 * (n / 5) + n % 5 : ℕ) : ℤ) : ℚ) =
        6 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ) := by norm_cast
    rw [hcastZ]
    have hexp : (6 * (n : ℚ)) / 5 =
        (6 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ)) + ((n % 5 : ℕ) : ℚ) / 5 := by
      rw [hcast]
      ring
    rw [hexp]
    constructor <;> linarith
  have houter : ⌊(7 : ℚ) / 6 * (⌊(6 * n : ℚ) / 5⌋ : ℚ)⌋ =
      ((7 * (n / 5) + n % 5 : ℕ) : ℤ) := by
    rw [hinner, Int.floor_eq_iff]
    have hcastZ2 : (((7 * (n / 5) + n % 5 : ℕ) : ℤ) : ℚ) =
        7 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ) := by norm_cast
    rw [hcastZ2]
    have hexp2 : (7 : ℚ) / 6 * (((6 * (n / 5) + n % 5 : ℕ) : ℤ) : ℚ) =
        (7 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ)) + ((n % 5 : ℕ) : ℚ) / 6 := by
      have hc : (((6 * (n / 5) + n % 5 : ℕ) : ℤ) : ℚ) =
          6 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ) := by norm_cast
      rw [hc]
      ring
    rw [hexp2]
    constructor <;> linarith
  rw [ha_form n, hA]
  simp only [P7049335754857642427.a, SequenceMachineLib.memo_apply]
  rw [houter]
  have hcast_int : (n : ℤ) = 5 * ((n / 5 : ℕ) : ℤ) + ((n % 5 : ℕ) : ℤ) := by
    exact_mod_cast hn_eq
  have hcastR : ((7 * (n / 5) + n % 5 : ℕ) : ℤ) =
      7 * ((n / 5 : ℕ) : ℤ) + ((n % 5 : ℕ) : ℤ) := by norm_cast
  rw [hcastR, hcast_int]
  ring
