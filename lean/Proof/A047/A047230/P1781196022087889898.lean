import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lcm(2, or(1, n))+n+1` -/
theorem A047230.P1781196022087889898.correct : A047230.P1781196022087889898.Spec := by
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
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hcop : ∀ k : ℕ, Nat.Coprime 2 (2 * k + 1) := by
    intro k
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rintro ⟨t, ht⟩
      omega)
  have ha_even : ∀ k : ℕ, (P1781196022087889898.a (2 * k) : ℤ) =
      3 * ((2 * k : ℕ) : ℤ) + 3 := by
    intro k
    simp only [P1781196022087889898.a, SequenceMachineLib.memo_apply]
    rw [hlor_even k, Nat.Coprime.lcm_eq_mul (hcop k)]
    push_cast
    ring
  have ha_odd : ∀ k : ℕ, (P1781196022087889898.a (2 * k + 1) : ℤ) =
      3 * ((2 * k + 1 : ℕ) : ℤ) + 1 := by
    intro k
    simp only [P1781196022087889898.a, SequenceMachineLib.memo_apply]
    rw [hlor_odd k, Nat.Coprime.lcm_eq_mul (hcop k)]
    push_cast
    ring
  have hb0 : P12586353145580073766.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5)
      (show (0 : ℕ) < [(3 : ℤ)].length by decide)
    simpa [P12586353145580073766.a] using h
  have hrec : ∀ n : ℕ, 1 ≤ n → P12586353145580073766.a n =
      6 * ((n : ℤ) + 1) - P12586353145580073766.a (n - 1) - 5 := by
    intro n hn
    have hlen : ([(3 : ℤ)] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) hlen
    have hlt : n - 1 < n := by omega
    simpa [P12586353145580073766.a, hlt] using h
  have hb_closed : ∀ n : ℕ,
      (Even n → P12586353145580073766.a n = 3 * (n : ℤ) + 3) ∧
      (Odd n → P12586353145580073766.a n = 3 * (n : ℤ) + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      constructor
      · intro hn
        obtain ⟨k, hk⟩ := hn
        have hk2 : n = 2 * k := by omega
        subst hk2
        by_cases hk0 : k = 0
        · subst hk0
          simpa using hb0
        · have hk1 : 1 ≤ k := by omega
          rw [hrec _ (by omega)]
          have hprev := (ih (2 * k - 1) (by omega)).2
            (show Odd (2 * k - 1) from ⟨k - 1, by omega⟩)
          rw [hprev]
          have hcast : (((2 * k - 1 : ℕ) : ℤ)) = 2 * (k : ℤ) - 1 := by omega
          rw [hcast]
          push_cast
          ring
      · intro hn
        obtain ⟨k, hk⟩ := hn
        subst hk
        rw [hrec _ (by omega)]
        have hprev := (ih (2 * k + 1 - 1) (by omega)).1
          (show Even (2 * k + 1 - 1) from ⟨k, by omega⟩)
        rw [hprev]
        have e : 2 * k + 1 - 1 = 2 * k := by omega
        rw [e]
        push_cast
        ring
  intro n
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have hk2 : n = 2 * k := by omega
    subst hk2
    have heq : A047230 (2 * k + 1) = P12586353145580073766.a (2 * k) := by
      simp only [A047230, Nat.add_sub_cancel]
    rw [heq, ha_even k, (hb_closed (2 * k)).1 (⟨k, by ring⟩ : Even (2 * k))]
  · obtain ⟨k, hk⟩ := hn
    subst hk
    have heq : A047230 (2 * k + 1 + 1) = P12586353145580073766.a (2 * k + 1) := by
      simp only [A047230, Nat.add_sub_cancel]
    rw [heq, ha_odd k, (hb_closed (2 * k + 1)).2 (⟨k, rfl⟩ : Odd (2 * k + 1))]
