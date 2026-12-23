import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[char[or(2, n)]]+n` -/
theorem A047273.P9265119715401742836.correct : A047273.P9265119715401742836.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P9265119715401742836.f2 j = Nat.lor 2 j := by
    intro j
    simp only [P9265119715401742836.f2, SequenceMachineLib.memo_apply]
  have h21 : Nat.testBit 2 1 = true := by decide
  have hbit : ∀ n : ℕ, Nat.testBit n 1 = true ↔ n % 4 = 2 ∨ n % 4 = 3 := by
    intro n
    simp [Nat.testBit] <;> omega
  have hbitlor : ∀ j : ℕ, Nat.testBit (Nat.lor 2 j) 1 = true := by
    intro j
    simp [Nat.testBit_lor, h21]
  have h2i : ∀ i : ℕ, i ≠ 1 → Nat.testBit 2 i = false := by
    intro i hi
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => exact absurd rfl hi
      | succ k =>
        show Nat.testBit 2 (k + 2) = false
        have hpos : 0 < 2 ^ k := by positivity
        have hlt : 2 < 2 ^ (k + 2) := by
          have heq : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
          omega
        have hdiv : 2 / 2 ^ (k + 2) = 0 := Nat.div_eq_of_lt hlt
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hlor_self : ∀ n : ℕ, Nat.testBit n 1 = true → Nat.lor 2 n = n := by
    intro n hn
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i = 1
    · subst hi
      simp [Nat.testBit_lor, h21, hn]
    · have h2 : Nat.testBit 2 i = false := h2i i hi
      simp [Nat.testBit_lor, h2]
  have hex : ∀ n : ℕ, (∃ j, P9265119715401742836.f2 j = n) ↔ n % 4 = 2 ∨ n % 4 = 3 := by
    intro n
    constructor
    · rintro ⟨j, hj⟩
      rw [hf2 j] at hj
      have hb : Nat.testBit n 1 = true := by
        rw [← hj]
        exact hbitlor j
      exact (hbit n).mp hb
    · intro hn
      refine ⟨n, ?_⟩
      rw [hf2 n]
      exact hlor_self n ((hbit n).mpr hn)
  have hf1_eq : ∀ n : ℕ, P9265119715401742836.f1 n =
      if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
    intro n
    simp only [P9265119715401742836.f1, SequenceMachineLib.memo_apply]
    by_cases hn : n % 4 = 2 ∨ n % 4 = 3
    · rw [if_pos ((hex n).mpr hn), if_pos hn]
    · rw [if_neg (fun h => hn ((hex n).mp h)), if_neg hn]
  have hf10 : P9265119715401742836.f1 0 = 0 := by
    rw [hf1_eq]
    decide
  have hf11 : P9265119715401742836.f1 1 = 0 := by
    rw [hf1_eq]
    decide
  have hf12 : P9265119715401742836.f1 2 = 1 := by
    rw [hf1_eq]
    decide
  have hf13 : P9265119715401742836.f1 3 = 1 := by
    rw [hf1_eq]
    decide
  have ha_step : ∀ k : ℕ, P9265119715401742836.a (k + 1) =
      P9265119715401742836.a k + P9265119715401742836.f1 (k + 1) + 1 := by
    intro k
    have hsum : (∑ j ∈ Finset.range (k + 1 + 1), P9265119715401742836.f1 j) =
        (∑ j ∈ Finset.range (k + 1), P9265119715401742836.f1 j) +
          P9265119715401742836.f1 (k + 1) :=
      Finset.sum_range_succ _ _
    simp only [P9265119715401742836.a, SequenceMachineLib.memo_apply]
    rw [hsum]
    omega
  have ha0 : P9265119715401742836.a 0 = 0 := by
    simp only [P9265119715401742836.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hf10]
  have ha1 : P9265119715401742836.a 1 = 1 := by
    simpa [ha0, hf11] using ha_step 0
  have ha2 : P9265119715401742836.a 2 = 3 := by
    simpa [ha1, hf12] using ha_step 1
  have ha3 : P9265119715401742836.a 3 = 5 := by
    simpa [ha2, hf13] using ha_step 2
  have hB0 : A047273.P5050912492785340480.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hB1 : A047273.P5050912492785340480.a 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hB2 : A047273.P5050912492785340480.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hB3 : A047273.P5050912492785340480.a 3 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [A047273.P5050912492785340480.a] using h
  have hb_rec : ∀ n : ℕ, 4 ≤ n →
      A047273.P5050912492785340480.a n =
        2 * A047273.P5050912492785340480.a (n - 1) -
          2 * A047273.P5050912492785340480.a (n - 2) +
            2 * A047273.P5050912492785340480.a (n - 3) -
              A047273.P5050912492785340480.a (n - 4) := by
    intro n hn
    have h := @SequenceMachineLib.rec_of_le ℤ _ [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) n
      (by simpa using hn)
    simpa [A047273.P5050912492785340480.a, show n - 1 < n by omega,
      show n - 2 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using h
  have key : ∀ n : ℕ, (P9265119715401742836.a n : ℤ) =
      A047273.P5050912492785340480.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
      · have hn : 4 ≤ n := by omega
        have hs1N : P9265119715401742836.a n =
            P9265119715401742836.a (n - 1) + P9265119715401742836.f1 n + 1 := by
          have htmp := ha_step (n - 1)
          rw [show n - 1 + 1 = n by omega] at htmp
          exact htmp
        have hs2N : P9265119715401742836.a (n - 1) =
            P9265119715401742836.a (n - 2) + P9265119715401742836.f1 (n - 1) + 1 := by
          have htmp := ha_step (n - 2)
          rw [show n - 2 + 1 = n - 1 by omega] at htmp
          exact htmp
        have hs3N : P9265119715401742836.a (n - 2) =
            P9265119715401742836.a (n - 3) + P9265119715401742836.f1 (n - 2) + 1 := by
          have htmp := ha_step (n - 3)
          rw [show n - 3 + 1 = n - 2 by omega] at htmp
          exact htmp
        have hs4N : P9265119715401742836.a (n - 3) =
            P9265119715401742836.a (n - 4) + P9265119715401742836.f1 (n - 3) + 1 := by
          have htmp := ha_step (n - 4)
          rw [show n - 4 + 1 = n - 3 by omega] at htmp
          exact htmp
        have hfrel : P9265119715401742836.f1 (n - 1) + P9265119715401742836.f1 (n - 3) =
            P9265119715401742836.f1 (n - 2) + P9265119715401742836.f1 n := by
          rw [hf1_eq (n - 1), hf1_eq (n - 3), hf1_eq (n - 2), hf1_eq n]
          have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
          rcases hmod with h | h | h | h
          · have e1 : (n - 1) % 4 = 3 := by omega
            have e2 : (n - 3) % 4 = 1 := by omega
            have e3 : (n - 2) % 4 = 2 := by omega
            rw [e1, e2, e3, h]
            decide
          · have e1 : (n - 1) % 4 = 0 := by omega
            have e2 : (n - 3) % 4 = 2 := by omega
            have e3 : (n - 2) % 4 = 3 := by omega
            rw [e1, e2, e3, h]
            decide
          · have e1 : (n - 1) % 4 = 1 := by omega
            have e2 : (n - 3) % 4 = 3 := by omega
            have e3 : (n - 2) % 4 = 0 := by omega
            rw [e1, e2, e3, h]
            decide
          · have e1 : (n - 1) % 4 = 2 := by omega
            have e2 : (n - 3) % 4 = 0 := by omega
            have e3 : (n - 2) % 4 = 1 := by omega
            rw [e1, e2, e3, h]
            decide
        have hs1 : (P9265119715401742836.a n : ℤ) =
            (P9265119715401742836.a (n - 1) : ℤ) +
              (P9265119715401742836.f1 n : ℤ) + 1 := by
          exact_mod_cast hs1N
        have hs2 : (P9265119715401742836.a (n - 1) : ℤ) =
            (P9265119715401742836.a (n - 2) : ℤ) +
              (P9265119715401742836.f1 (n - 1) : ℤ) + 1 := by
          exact_mod_cast hs2N
        have hs3 : (P9265119715401742836.a (n - 2) : ℤ) =
            (P9265119715401742836.a (n - 3) : ℤ) +
              (P9265119715401742836.f1 (n - 2) : ℤ) + 1 := by
          exact_mod_cast hs3N
        have hs4 : (P9265119715401742836.a (n - 3) : ℤ) =
            (P9265119715401742836.a (n - 4) : ℤ) +
              (P9265119715401742836.f1 (n - 3) : ℤ) + 1 := by
          exact_mod_cast hs4N
        have hfrelZ : (P9265119715401742836.f1 (n - 1) : ℤ) +
            (P9265119715401742836.f1 (n - 3) : ℤ) =
            (P9265119715401742836.f1 (n - 2) : ℤ) +
              (P9265119715401742836.f1 n : ℤ) := by
          exact_mod_cast hfrel
        rw [hb_rec n hn, ← IH (n - 1) (by omega), ← IH (n - 2) (by omega),
          ← IH (n - 3) (by omega), ← IH (n - 4) (by omega)]
        linear_combination hs1 - hs2 + hs3 - hs4 - hfrelZ
  rw [key n]
  simp only [A047273, Nat.add_sub_cancel]
