import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(n², 3%(n+3))]` -/
theorem A047217.P10779589152183510066.correct : A047217.P10779589152183510066.Spec := by
  intro n
  have hf : ∀ j : ℕ, P10779589152183510066.f1 j =
      if j = 0 then 0 else if 3 ∣ j then 3 else 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp [P10779589152183510066.f1]
    · have hjpos : 0 < j := by omega
      have hmod3 : 3 % (j + 3) = 3 := Nat.mod_eq_of_lt (by omega)
      by_cases hdvd : 3 ∣ j
      · have hdiv2 : 3 ∣ j ^ 2 := by
          obtain ⟨k, hk⟩ := hdvd
          exact ⟨3 * k ^ 2, by rw [hk]; ring⟩
        have hgcd : Nat.gcd (j ^ 2) 3 = 3 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hdiv2 dvd_rfl)
        simp only [P10779589152183510066.f1, SequenceMachineLib.memo_apply, hmod3, hgcd]
        simp [hj0, hdvd]
      · have hmodne : j % 3 ≠ 0 := by
          intro h
          exact hdvd (Nat.dvd_of_mod_eq_zero h)
        have hmodlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
        have hpowmod : (j ^ 2) % 3 = 1 := by
          have h1 : (j ^ 2) % 3 = ((j % 3) ^ 2) % 3 := by
            rw [Nat.pow_mod]
          rw [h1]
          have hcases : j % 3 = 1 ∨ j % 3 = 2 := by omega
          rcases hcases with h | h <;> simp [h]
        have hgcd : Nat.gcd (j ^ 2) 3 = 1 := by
          first
            | rw [Nat.gcd_comm (j ^ 2) 3, Nat.gcd_rec, hpowmod, Nat.gcd_one_left]
            | rw [Nat.gcd_rec, hpowmod, Nat.gcd_one_right]
        simp only [P10779589152183510066.f1, SequenceMachineLib.memo_apply, hmod3, hgcd]
        simp [hj0, hdvd]
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), P10779589152183510066.f1 j) =
      k + 2 * (k / 3) := by
    intro k
    induction k with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      have hk0 : k + 1 ≠ 0 := by omega
      by_cases hdvd : 3 ∣ k + 1
      · have hdiv : (k + 1) / 3 = k / 3 + 1 := by
          obtain ⟨t, ht⟩ := hdvd
          omega
        rw [if_neg hk0, if_pos hdvd, hdiv]
        ring
      · have hmodne : (k + 1) % 3 ≠ 0 := by
          intro h
          exact hdvd (Nat.dvd_of_mod_eq_zero h)
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [if_neg hk0, if_neg hdvd, hdiv]
        ring
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have hdecomp : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
    have hmodlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    have hdecompQ : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by
      exact_mod_cast hdecomp.symm
    rw [Int.floor_eq_iff]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    constructor
    · have hnn : (0 : ℚ) ≤ ((m % 3 : ℕ) : ℚ) / 3 := by positivity
      linarith
    · have hlt : ((m % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmodlt
      linarith
  have hfinal : (((∑ j ∈ Finset.range (n + 1), P10779589152183510066.f1 j) : ℕ) : ℤ) =
      (n : ℤ) + 2 * ⌊(n : ℚ) / 3⌋ := by
    simp [hsum n, hfloor n]
  simpa [P10779589152183510066.a, SequenceMachineLib.memo_apply, A047217,
    A047217.P5680528817059073200.a] using hfinal
