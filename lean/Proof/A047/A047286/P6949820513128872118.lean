import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*n-xor(2, n-1)/4)` -/
theorem A047286.P6949820513128872118.correct : A047286.P6949820513128872118.Spec := by
  intro n
  have hR0 : P1797588909138045173.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 1
    simpa using h
  have hR1 : P1797588909138045173.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 2
    simpa using h
  have hR2 : P1797588909138045173.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 3
    simpa using h
  have hR3 : P1797588909138045173.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 6
    simpa using h
  have hR4 : P1797588909138045173.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 8
    simpa using h
  have hstepR : ∀ m, 5 ≤ m → P1797588909138045173.a m = P1797588909138045173.a (m - 1) + P1797588909138045173.a (m - 4) - P1797588909138045173.a (m - 5) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) (by show 5 ≤ m; omega)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) m = SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 1) + SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 4) - SequenceMachineLib.rec [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 5)
    have hlt1 : m - 1 < m := by omega
    have hlt4 : m - 4 < m := by omega
    have hlt5 : m - 5 < m := by omega
    simpa [hlt1, hlt4, hlt5] using h
  have hkey : ∀ m, P1797588909138045173.a m = 7 * ((m / 4 : ℕ) : ℤ) + (if m % 4 = 0 then 1 else if m % 4 = 1 then 2 else if m % 4 = 2 then 3 else 6) := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm5 : m < 5
    · interval_cases m <;> simp [hR0, hR1, hR2, hR3, hR4]
    · push Not at hm5
      rw [hstepR m hm5, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega)]
      have hmodcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
        have hlt := Nat.mod_lt m (show 0 < 4 by norm_num)
        omega
      rcases hmodcases with hm | hm | hm | hm
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 0 := ⟨m / 4, by omega⟩
        have ht : 2 ≤ t := by omega
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
        have e1 : 4 * (u + 2) + 0 - 1 = 4 * (u + 1) + 3 := by omega
        have e4 : 4 * (u + 2) + 0 - 4 = 4 * (u + 1) + 0 := by omega
        have e5 : 4 * (u + 2) + 0 - 5 = 4 * u + 3 := by omega
        rw [e1, e4, e5]
        have d1 : (4 * (u + 1) + 3) / 4 = u + 1 := by omega
        have m1 : (4 * (u + 1) + 3) % 4 = 3 := by omega
        have d4 : (4 * (u + 1) + 0) / 4 = u + 1 := by omega
        have m4 : (4 * (u + 1) + 0) % 4 = 0 := by omega
        have d5 : (4 * u + 3) / 4 = u := by omega
        have m5 : (4 * u + 3) % 4 = 3 := by omega
        have dn : (4 * (u + 2) + 0) / 4 = u + 2 := by omega
        have mn : (4 * (u + 2) + 0) % 4 = 0 := by omega
        simp [d1, m1, d4, m4, d5, m5, dn, mn]
        ring
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 1 := ⟨m / 4, by omega⟩
        have ht : 1 ≤ t := by omega
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have e1 : 4 * (u + 1) + 1 - 1 = 4 * (u + 1) + 0 := by omega
        have e4 : 4 * (u + 1) + 1 - 4 = 4 * u + 1 := by omega
        have e5 : 4 * (u + 1) + 1 - 5 = 4 * u + 0 := by omega
        rw [e1, e4, e5]
        have d1 : (4 * (u + 1) + 0) / 4 = u + 1 := by omega
        have m1 : (4 * (u + 1) + 0) % 4 = 0 := by omega
        have d4 : (4 * u + 1) / 4 = u := by omega
        have m4 : (4 * u + 1) % 4 = 1 := by omega
        have d5 : (4 * u + 0) / 4 = u := by omega
        have m5 : (4 * u + 0) % 4 = 0 := by omega
        have dn : (4 * (u + 1) + 1) / 4 = u + 1 := by omega
        have mn : (4 * (u + 1) + 1) % 4 = 1 := by omega
        simp [d1, m1, d4, m4, d5, m5, dn, mn]
        ring
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 2 := ⟨m / 4, by omega⟩
        have ht : 1 ≤ t := by omega
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have e1 : 4 * (u + 1) + 2 - 1 = 4 * (u + 1) + 1 := by omega
        have e4 : 4 * (u + 1) + 2 - 4 = 4 * u + 2 := by omega
        have e5 : 4 * (u + 1) + 2 - 5 = 4 * u + 1 := by omega
        rw [e1, e4, e5]
        have d1 : (4 * (u + 1) + 1) / 4 = u + 1 := by omega
        have m1 : (4 * (u + 1) + 1) % 4 = 1 := by omega
        have d4 : (4 * u + 2) / 4 = u := by omega
        have m4 : (4 * u + 2) % 4 = 2 := by omega
        have d5 : (4 * u + 1) / 4 = u := by omega
        have m5 : (4 * u + 1) % 4 = 1 := by omega
        have dn : (4 * (u + 1) + 2) / 4 = u + 1 := by omega
        have mn : (4 * (u + 1) + 2) % 4 = 2 := by omega
        simp [d1, m1, d4, m4, d5, m5, dn, mn]
        ring
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 3 := ⟨m / 4, by omega⟩
        have ht : 1 ≤ t := by omega
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have e1 : 4 * (u + 1) + 3 - 1 = 4 * (u + 1) + 2 := by omega
        have e4 : 4 * (u + 1) + 3 - 4 = 4 * u + 3 := by omega
        have e5 : 4 * (u + 1) + 3 - 5 = 4 * u + 2 := by omega
        rw [e1, e4, e5]
        have d1 : (4 * (u + 1) + 2) / 4 = u + 1 := by omega
        have m1 : (4 * (u + 1) + 2) % 4 = 2 := by omega
        have d4 : (4 * u + 3) / 4 = u := by omega
        have m4 : (4 * u + 3) % 4 = 3 := by omega
        have d5 : (4 * u + 2) / 4 = u := by omega
        have m5 : (4 * u + 2) % 4 = 2 := by omega
        have dn : (4 * (u + 1) + 3) / 4 = u + 1 := by omega
        have mn : (4 * (u + 1) + 3) % 4 = 3 := by omega
        simp [d1, m1, d4, m4, d5, m5, dn, mn]
        ring
  have htb : ∀ x i : ℕ, Nat.testBit x i = decide ((x / 2 ^ i) % 2 = 1) := by
    intro x i
    by_cases h : x / 2 ^ i % 2 = 1 <;> simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h]
  have hxor : ∀ t r s : ℕ, r < 4 → s < 4 → r % 2 = s % 2 → ¬ ((r / 2) % 2 = (s / 2) % 2) → (2 ^^^ (4 * t + r)) = 4 * t + s := by
    intro t r s hr hs hb0 hb1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    by_cases hi : i < 2
    · interval_cases i
      · simp only [htb, pow_zero]
        have er : (4 * t + r) / 1 % 2 = r % 2 := by omega
        have es : (4 * t + s) / 1 % 2 = s % 2 := by omega
        rw [er, es, hb0]
        simp
      · simp only [htb, pow_one]
        have er : (4 * t + r) / 2 % 2 = (r / 2) % 2 := by omega
        have es : (4 * t + s) / 2 % 2 = (s / 2) % 2 := by omega
        rw [er, es]
        have hrb : (r / 2) % 2 = 0 ∨ (r / 2) % 2 = 1 := by
          have hlt := Nat.mod_lt (r / 2) (show 0 < 2 by norm_num)
          omega
        have hsb : (s / 2) % 2 = 0 ∨ (s / 2) % 2 = 1 := by
          have hlt := Nat.mod_lt (s / 2) (show 0 < 2 by norm_num)
          omega
        rcases hrb with hrb | hrb <;> rcases hsb with hsb | hsb <;> rw [hrb, hsb] <;> simp_all
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simp only [htb]
      have hp : 0 < 2 ^ j := pow_pos (by norm_num) j
      have epow : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by
        rw [pow_add]
        ring
      have h2 : (2 : ℕ) / 2 ^ (j + 2) = 0 := by
        apply Nat.div_eq_of_lt
        rw [epow]
        omega
      have er : (4 * t + r) / 2 ^ (j + 2) = t / 2 ^ j := by
        rw [epow, ← Nat.div_div_eq_div_mul]
        have h4 : (4 * t + r) / 4 = t := by omega
        rw [h4]
      have es : (4 * t + s) / 2 ^ (j + 2) = t / 2 ^ j := by
        rw [epow, ← Nat.div_div_eq_div_mul]
        have h4 : (4 * t + s) / 4 = t := by omega
        rw [h4]
      rw [h2, er, es]
      simp
  have hInt : ∀ k : ℕ, Int.xor 2 (k : ℤ) = ((2 ^^^ k : ℕ) : ℤ) := by
    intro k
    first
      | rfl
      | simp [Int.xor]
      | simp
  have hLHS : ∀ m, P6949820513128872118.a m = 7 * ((m / 4 : ℕ) : ℤ) + (if m % 4 = 0 then 1 else if m % 4 = 1 then 2 else if m % 4 = 2 then 3 else 6) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have hx : Int.xor 2 (((0 : ℕ) : ℤ) - 1) = -3 := by decide
      simp only [P6949820513128872118.a, SequenceMachineLib.memo_apply]
      rw [hx]
      norm_num [SequenceMachineLib.roundAway, Int.floor_eq_iff]
    · have hm1 : 1 ≤ m := by omega
      have hmodcases : (m - 1) % 4 = 0 ∨ (m - 1) % 4 = 1 ∨ (m - 1) % 4 = 2 ∨ (m - 1) % 4 = 3 := by
        have hlt := Nat.mod_lt (m - 1) (show 0 < 4 by norm_num)
        omega
      rcases hmodcases with hm | hm | hm | hm
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 0 + 1 := ⟨(m - 1) / 4, by omega⟩
        have hxZ : Int.xor 2 (((4 * t + 0 + 1 : ℕ) : ℤ) - 1) = 4 * (t : ℤ) + 2 := by
          have hc : (((4 * t + 0 + 1 : ℕ) : ℤ) - 1) = ((4 * t + 0 : ℕ) : ℤ) := by push_cast; ring
          have hnat : (2 ^^^ (4 * t + 0)) = 4 * t + 2 := hxor t 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [hc, hInt, hnat]
          push_cast; ring
        have hxQ : ((Int.xor 2 (((4 * t + 0 + 1 : ℕ) : ℤ) - 1) : ℤ) : ℚ) = 4 * (t : ℚ) + 2 := by exact_mod_cast hxZ
        have hnQ : ((4 * t + 0 + 1 : ℕ) : ℚ) = 4 * (t : ℚ) + 1 := by push_cast; ring
        have hRHS : 7 * (((4 * t + 0 + 1) / 4 : ℕ) : ℤ) + (if (4 * t + 0 + 1) % 4 = 0 then 1 else if (4 * t + 0 + 1) % 4 = 1 then 2 else if (4 * t + 0 + 1) % 4 = 2 then 3 else 6) = 7 * (t : ℤ) + 2 := by
          have hd : (4 * t + 0 + 1) / 4 = t := by omega
          have hmo : (4 * t + 0 + 1) % 4 = 1 := by omega
          simp [hd, hmo]
        have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        simp only [P6949820513128872118.a, SequenceMachineLib.memo_apply]
        rw [hRHS, hnQ, hxQ]
        unfold SequenceMachineLib.roundAway
        rw [if_pos (by linarith)]
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 1 + 1 := ⟨(m - 1) / 4, by omega⟩
        have hxZ : Int.xor 2 (((4 * t + 1 + 1 : ℕ) : ℤ) - 1) = 4 * (t : ℤ) + 3 := by
          have hc : (((4 * t + 1 + 1 : ℕ) : ℤ) - 1) = ((4 * t + 1 : ℕ) : ℤ) := by push_cast; ring
          have hnat : (2 ^^^ (4 * t + 1)) = 4 * t + 3 := hxor t 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [hc, hInt, hnat]
          push_cast; ring
        have hxQ : ((Int.xor 2 (((4 * t + 1 + 1 : ℕ) : ℤ) - 1) : ℤ) : ℚ) = 4 * (t : ℚ) + 3 := by exact_mod_cast hxZ
        have hnQ : ((4 * t + 1 + 1 : ℕ) : ℚ) = 4 * (t : ℚ) + 2 := by push_cast; ring
        have hRHS : 7 * (((4 * t + 1 + 1) / 4 : ℕ) : ℤ) + (if (4 * t + 1 + 1) % 4 = 0 then 1 else if (4 * t + 1 + 1) % 4 = 1 then 2 else if (4 * t + 1 + 1) % 4 = 2 then 3 else 6) = 7 * (t : ℤ) + 3 := by
          have hd : (4 * t + 1 + 1) / 4 = t := by omega
          have hmo : (4 * t + 1 + 1) % 4 = 2 := by omega
          simp [hd, hmo]
        have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        simp only [P6949820513128872118.a, SequenceMachineLib.memo_apply]
        rw [hRHS, hnQ, hxQ]
        unfold SequenceMachineLib.roundAway
        rw [if_pos (by linarith)]
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 2 + 1 := ⟨(m - 1) / 4, by omega⟩
        have hxZ : Int.xor 2 (((4 * t + 2 + 1 : ℕ) : ℤ) - 1) = 4 * (t : ℤ) + 0 := by
          have hc : (((4 * t + 2 + 1 : ℕ) : ℤ) - 1) = ((4 * t + 2 : ℕ) : ℤ) := by push_cast; ring
          have hnat : (2 ^^^ (4 * t + 2)) = 4 * t + 0 := hxor t 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [hc, hInt, hnat]
          push_cast; ring
        have hxQ : ((Int.xor 2 (((4 * t + 2 + 1 : ℕ) : ℤ) - 1) : ℤ) : ℚ) = 4 * (t : ℚ) + 0 := by exact_mod_cast hxZ
        have hnQ : ((4 * t + 2 + 1 : ℕ) : ℚ) = 4 * (t : ℚ) + 3 := by push_cast; ring
        have hRHS : 7 * (((4 * t + 2 + 1) / 4 : ℕ) : ℤ) + (if (4 * t + 2 + 1) % 4 = 0 then 1 else if (4 * t + 2 + 1) % 4 = 1 then 2 else if (4 * t + 2 + 1) % 4 = 2 then 3 else 6) = 7 * (t : ℤ) + 6 := by
          have hd : (4 * t + 2 + 1) / 4 = t := by omega
          have hmo : (4 * t + 2 + 1) % 4 = 3 := by omega
          simp [hd, hmo]
        have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        simp only [P6949820513128872118.a, SequenceMachineLib.memo_apply]
        rw [hRHS, hnQ, hxQ]
        unfold SequenceMachineLib.roundAway
        rw [if_pos (by linarith)]
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 3 + 1 := ⟨(m - 1) / 4, by omega⟩
        have hxZ : Int.xor 2 (((4 * t + 3 + 1 : ℕ) : ℤ) - 1) = 4 * (t : ℤ) + 1 := by
          have hc : (((4 * t + 3 + 1 : ℕ) : ℤ) - 1) = ((4 * t + 3 : ℕ) : ℤ) := by push_cast; ring
          have hnat : (2 ^^^ (4 * t + 3)) = 4 * t + 1 := hxor t 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [hc, hInt, hnat]
          push_cast; ring
        have hxQ : ((Int.xor 2 (((4 * t + 3 + 1 : ℕ) : ℤ) - 1) : ℤ) : ℚ) = 4 * (t : ℚ) + 1 := by exact_mod_cast hxZ
        have hnQ : ((4 * t + 3 + 1 : ℕ) : ℚ) = 4 * (t : ℚ) + 4 := by push_cast; ring
        have hRHS : 7 * (((4 * t + 3 + 1) / 4 : ℕ) : ℤ) + (if (4 * t + 3 + 1) % 4 = 0 then 1 else if (4 * t + 3 + 1) % 4 = 1 then 2 else if (4 * t + 3 + 1) % 4 = 2 then 3 else 6) = 7 * ((t : ℤ) + 1) + 1 := by
          have hd : (4 * t + 3 + 1) / 4 = t + 1 := by omega
          have hmo : (4 * t + 3 + 1) % 4 = 0 := by omega
          simp [hd, hmo]
        have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        simp only [P6949820513128872118.a, SequenceMachineLib.memo_apply]
        rw [hRHS, hnQ, hxQ]
        unfold SequenceMachineLib.roundAway
        rw [if_pos (by linarith)]
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
  rw [hLHS n]
  simp only [A047286, Nat.add_sub_cancel]
  exact (hkey n).symm
