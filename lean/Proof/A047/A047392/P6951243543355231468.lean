import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(7*n, -4)/4` -/
theorem A047392.P6951243543355231468.correct : A047392.P6951243543355231468.Spec := by
  intro n
  have hA : ∀ m i : ℕ, Nat.testBit (4 * (m / 4)) (i + 2) = Nat.testBit m (i + 2) := by
    intro m i
    have hdiv : (4 * (m / 4)) / 2 ^ (i + 2) = m / 2 ^ (i + 2) := by
      have hpow : (2 : ℕ) ^ (i + 2) = 4 * 2 ^ i := by
        rw [pow_add]
        ring
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hnum : (4 * (m / 4)) / 4 = m / 4 := by omega
      rw [hnum]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hB : ∀ i : ℕ, Nat.testBit 3 (i + 2) = false := by
    intro i
    have hpos : 0 < (2 : ℕ) ^ i := by positivity
    have hpow : (2 : ℕ) ^ (i + 2) = 4 * 2 ^ i := by
      rw [pow_add]
      ring
    have hlt : 3 < 2 ^ (i + 2) := by omega
    have hdiv0 : 3 / 2 ^ (i + 2) = 0 := Nat.div_eq_of_lt hlt
    simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hdiv0]
  have hr0 : ∀ q : ℕ, Nat.testBit (4 * q) 0 = false := by
    intro q
    have e : 4 * q = 2 * (2 * q) := by ring
    have hmod : (4 * q) % 2 = 0 := by omega
    simp [Nat.testBit, Nat.bodd, e, hmod]
  have hr1 : ∀ q : ℕ, Nat.testBit (4 * q) 1 = false := by
    intro q
    have e : (4 * q) >>> 1 = 2 * q := by
      rw [Nat.shiftRight_eq_div_pow]
      norm_num <;> omega
    have hmod : ((4 * q) / 2) % 2 = 0 := by omega
    simp [Nat.testBit, Nat.bodd, e, hmod]
  have hldiff : ∀ m : ℕ, m.ldiff 3 = 4 * (m / 4) := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h3 : Nat.testBit 3 0 = true := rfl
      rw [Nat.testBit_ldiff, h3, hr0]
      simp
    | succ i =>
      cases i with
      | zero =>
        have h3 : Nat.testBit 3 1 = true := rfl
        rw [Nat.testBit_ldiff, h3, hr1]
        simp
      | succ i =>
        show Nat.testBit (m.ldiff 3) (i + 2) = Nat.testBit (4 * (m / 4)) (i + 2)
        rw [Nat.testBit_ldiff, hB i, hA m i]
        simp
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-4) = ((m.ldiff 3 : ℕ) : ℤ) := by
    intro m
    have e : Int.land (Int.ofNat m) (-4) = ((m.ldiff 3 : ℕ) : ℤ) := rfl
    exact e
  have hfloor : ⌊(3 * (n : ℚ)) / 4⌋ = (((3 * n) / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have hq1 : 4 * ((3 * n) / 4) ≤ 3 * n := by omega
      have h1 : (4 : ℚ) * (((3 * n) / 4 : ℕ) : ℚ) ≤ 3 * (n : ℚ) := by
        exact_mod_cast hq1
      simp only [Int.cast_natCast]
      linarith
    · have hq2 : 3 * n < 4 * (((3 * n) / 4) + 1) := by omega
      have h2 : 3 * (n : ℚ) < 4 * ((((3 * n) / 4 : ℕ) : ℚ) + 1) := by
        exact_mod_cast hq2
      simp only [Int.cast_natCast]
      linarith
  simp only [P6951243543355231468.a, A047392, P7919398381241261674.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have h7 : (7 * (n : ℤ)) = ((7 * n : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h7, hland, hldiff, hfloor]
  have hdivnat : (7 * n) / 4 = n + (3 * n) / 4 := by omega
  rw [hdivnat]
  push_cast
  ring
