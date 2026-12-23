import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(5*n, -2)/2` -/
theorem A047215.P4350872082889475587.correct : A047215.P4350872082889475587.Spec := by
  intro n
  have h1succ : ∀ j : ℕ, Nat.testBit 1 (j + 1) = false := by
    intro j
    rw [Nat.testBit_succ]
    simp
  have hldiff_even : ∀ k : ℕ, (2 * k).ldiff 1 = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ldiff]
    cases i with
    | zero => simp
    | succ i => simp [h1succ]
  have hldiff_odd : ∀ k : ℕ, (2 * k + 1).ldiff 1 = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ldiff]
    cases i with
    | zero => simp
    | succ i =>
        have hd1 : (2 * k + 1) / 2 = k := by omega
        have hd2 : (2 * k) / 2 = k := by omega
        simp [h1succ, Nat.testBit_succ, hd1, hd2]
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-2) = ((m.ldiff 1 : ℕ) : ℤ) := by
    intro m
    rfl
  show ((Int.land (5 * (n : ℤ)) (-2) : ℚ) / 2) = ((⌊(5 * (n : ℚ)) / 2⌋ : ℤ) : ℚ)
  have hc : (5 * (n : ℤ)) = ((5 * n : ℕ) : ℤ) := by simp
  rw [hc, hland]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hm : 5 * (k + k) = 2 * (5 * k) := by ring
    rw [hm, hldiff_even]
    have heq : (5 * ((k + k : ℕ) : ℚ)) / 2 = ((5 * k : ℕ) : ℚ) := by
      push_cast
      ring
    rw [heq]
    have hfloor : ⌊(((5 * k : ℕ) : ℚ))⌋ = (((5 * k : ℕ) : ℤ)) :=
      Int.floor_natCast _
    rw [hfloor]
    push_cast
    ring
  · subst hk
    have hm : 5 * (2 * k + 1) = 2 * (5 * k + 2) + 1 := by ring
    rw [hm, hldiff_odd]
    have heq : (5 * ((2 * k + 1 : ℕ) : ℚ)) / 2 = ((5 * k + 2 : ℕ) : ℚ) + 1 / 2 := by
      push_cast
      ring
    have hfloor : ⌊(5 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌋ = (((5 * k + 2 : ℕ) : ℤ)) := by
      rw [heq, Int.floor_eq_iff]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hfloor]
    push_cast
    ring
