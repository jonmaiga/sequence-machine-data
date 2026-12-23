import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(n², 3%(n+2))]` -/
theorem A047223.P9047627601526501133.correct : A047223.P9047627601526501133.Spec := by
  intro n
  have hf : ∀ j : ℕ, 1 ≤ j →
      P9047627601526501133.f1 j = if 3 ∣ j then 3 else 1 := by
    intro j hj
    by_cases hj1 : j = 1
    · subst hj1
      simp [P9047627601526501133.f1]
    · have hj2 : 2 ≤ j := by omega
      have hmod : 3 % (j + 2) = 3 := Nat.mod_eq_of_lt (by omega)
      simp only [P9047627601526501133.f1, SequenceMachineLib.memo_apply, hmod]
      have hgpos : 0 < Nat.gcd (j ^ 2) 3 := by
        by_contra hcon
        have hz : Nat.gcd (j ^ 2) 3 = 0 := by omega
        have hdvd := Nat.gcd_dvd_right (j ^ 2) 3
        rw [hz] at hdvd
        exact (by decide : ¬ (0 ∣ 3)) hdvd
      by_cases hd : 3 ∣ j
      · rw [if_pos hd]
        have h3dvd : 3 ∣ j ^ 2 := by
          obtain ⟨k, hk⟩ := hd
          exact ⟨3 * k ^ 2, by rw [hk]; ring⟩
        exact le_antisymm
          (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _))
          (Nat.le_of_dvd hgpos (Nat.dvd_gcd h3dvd dvd_rfl))
      · rw [if_neg hd]
        have hdvd3 := Nat.gcd_dvd_right (j ^ 2) 3
        have hle3 : Nat.gcd (j ^ 2) 3 ≤ 3 :=
          Nat.le_of_dvd (by norm_num) hdvd3
        have hne2 : Nat.gcd (j ^ 2) 3 ≠ 2 := by
          intro hbad
          rw [hbad] at hdvd3
          exact (by decide : ¬ (2 ∣ 3)) hdvd3
        have hne3 : Nat.gcd (j ^ 2) 3 ≠ 3 := by
          intro hbad
          have hdvd_sq : 3 ∣ j ^ 2 := by
            have htmp := Nat.gcd_dvd_left (j ^ 2) 3
            rwa [hbad] at htmp
          have hmodj : j % 3 = 1 ∨ j % 3 = 2 := by
            have hlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
            have hne0 : j % 3 ≠ 0 := by
              intro hzero
              exact hd (Nat.dvd_of_mod_eq_zero hzero)
            omega
          have hsq0 : (j ^ 2) % 3 = 0 := by
            obtain ⟨k, hk⟩ := hdvd_sq
            rw [hk]
            simp
          have hpow : (j ^ 2) % 3 = ((j % 3) ^ 2) % 3 := Nat.pow_mod j 2 3
          rw [hpow] at hsq0
          rcases hmodj with hmodj | hmodj <;> rw [hmodj] at hsq0 <;>
            norm_num at hsq0
        omega
  have key : ∀ m : ℕ, P9047627601526501133.a m = (m + 1) + 2 * (m / 3) := by
    intro m
    induction m with
    | zero => simp [P9047627601526501133.a, P9047627601526501133.f1]
    | succ m ih =>
      have ha : P9047627601526501133.a (m + 1) =
          P9047627601526501133.a m + P9047627601526501133.f1 (m + 1) := by
        simp only [P9047627601526501133.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [ha, ih, hf (m + 1) (by omega)]
      by_cases hd : 3 ∣ (m + 1)
      · rw [if_pos hd]
        omega
      · rw [if_neg hd]
        omega
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1 : (3 : ℚ) * ((m / 3 : ℕ) : ℚ) ≤ (m : ℚ) := by
      have h : 3 * (m / 3) ≤ m := by omega
      exact_mod_cast h
    have h2 : (m : ℚ) < 3 * (((m / 3 : ℕ) : ℚ) + 1) := by
      have h : m < 3 * (m / 3 + 1) := by omega
      exact_mod_cast h
    constructor <;> linarith
  simp only [A047223, A047223.P7534616584620956338.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor n, key n]
  push_cast
  ring
