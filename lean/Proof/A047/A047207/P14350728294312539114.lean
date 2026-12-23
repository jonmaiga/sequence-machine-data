import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(xor(1, n)/4)+n` -/
theorem A047207.P14350728294312539114.correct : A047207.P14350728294312539114.Spec := by
  intro n
  have hb : ∀ m, P14350728294312539114.a m = (m : ℤ) + (((Nat.xor 1 m + 2) / 4 : ℕ) : ℤ) := by
    intro m
    have hge : (0 : ℚ) ≤ (Nat.xor 1 m : ℚ) / 4 := by positivity
    have hfloor : ⌊(Nat.xor 1 m : ℚ) / 4 + 1 / 2⌋ = (((Nat.xor 1 m + 2) / 4 : ℕ) : ℤ) := by
      have h1 : (4 : ℚ) * (((Nat.xor 1 m + 2) / 4 : ℕ) : ℚ) ≤ (Nat.xor 1 m : ℚ) + 2 := by
        exact_mod_cast (show 4 * ((Nat.xor 1 m + 2) / 4) ≤ Nat.xor 1 m + 2 by omega)
      have h2 : (Nat.xor 1 m : ℚ) + 2 < 4 * (((Nat.xor 1 m + 2) / 4 : ℕ) : ℚ) + 4 := by
        exact_mod_cast (show Nat.xor 1 m + 2 < 4 * ((Nat.xor 1 m + 2) / 4) + 4 by omega)
      rw [Int.floor_eq_iff]
      have hcast : ((((Nat.xor 1 m + 2) / 4 : ℕ) : ℤ) : ℚ) = (((Nat.xor 1 m + 2) / 4 : ℕ) : ℚ) := by
        exact_mod_cast rfl
      rw [hcast]
      constructor <;> linarith
    have hround : SequenceMachineLib.roundAway ((Nat.xor 1 m : ℚ) / 4) = ⌊(Nat.xor 1 m : ℚ) / 4 + 1 / 2⌋ := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos hge]
    simp only [P14350728294312539114.a, SequenceMachineLib.memo_apply]
    rw [hround, hfloor]
    ring
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    show (1 ^^^ (2 * k)) = 2 * k + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have s1 : (2 * k) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * k + 1) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hx_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    show (1 ^^^ (2 * k + 1)) = 2 * k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k + 1) / 2 = k := by omega
      have d2 : (2 * k) / 2 = k := by omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, d1, d2]
  have hx : ∀ m, Nat.xor 1 m = m + 1 - 2 * (m % 2) := by
    intro m
    have hex : (∃ k, m = 2 * k) ∨ (∃ k, m = 2 * k + 1) := by
      by_cases hm : m % 2 = 0
      · left
        exact ⟨m / 2, by omega⟩
      · right
        exact ⟨m / 2, by omega⟩
    rcases hex with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hx_even]
      omega
    · rw [hx_odd]
      omega
  have hrecB : ∀ n, 5 ≤ n → P14350728294312539114.a n = P14350728294312539114.a (n - 1) + P14350728294312539114.a (n - 4) - P14350728294312539114.a (n - 5) := by
    intro n hn
    rw [hb n, hb (n - 1), hb (n - 4), hb (n - 5)]
    have e0 := hx n
    have e1 := hx (n - 1)
    have e2 := hx (n - 4)
    have e3 := hx (n - 5)
    omega
  have hrecR : ∀ n, 5 ≤ n → P5182596554560112218.a n = P5182596554560112218.a (n - 1) + P5182596554560112218.a (n - 4) - P5182596554560112218.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 3, 4, 5] : List ℤ).length ≤ n := hn
    simp only [P5182596554560112218.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hr0 : P5182596554560112218.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 5] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P5182596554560112218.a] using h
  have hr1 : P5182596554560112218.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 5] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P5182596554560112218.a] using h
  have hr2 : P5182596554560112218.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 5] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P5182596554560112218.a] using h
  have hr3 : P5182596554560112218.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 5] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P5182596554560112218.a] using h
  have hr4 : P5182596554560112218.a 4 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 5] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P5182596554560112218.a] using h
  have hbase : ∀ m, m < 5 → P14350728294312539114.a m = P5182596554560112218.a m := by
    intro m hm
    have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm' with rfl | rfl | rfl | rfl | rfl
    · rw [hb 0, hr0]; decide
    · rw [hb 1, hr1]; decide
    · rw [hb 2, hr2]; decide
    · rw [hb 3, hr3]; decide
    · rw [hb 4, hr4]; decide
  have hRHS : ∀ m, A047207 (m + 1) = P5182596554560112218.a m := by
    intro m
    simp [A047207]
  have main : ∀ N n, n < N → P14350728294312539114.a n = A047207 (n + 1) := by
    intro N
    induction N with
    | zero =>
      intro n hn
      omega
    | succ N ihN =>
      intro n hn
      by_cases hsmall : n < 5
      · rw [hRHS]
        exact hbase n hsmall
      · have hn5 : 5 ≤ n := by omega
        have e1 : P14350728294312539114.a (n - 1) = P5182596554560112218.a (n - 1) := by
          have h := ihN (n - 1) (by omega)
          rwa [hRHS] at h
        have e2 : P14350728294312539114.a (n - 4) = P5182596554560112218.a (n - 4) := by
          have h := ihN (n - 4) (by omega)
          rwa [hRHS] at h
        have e3 : P14350728294312539114.a (n - 5) = P5182596554560112218.a (n - 5) := by
          have h := ihN (n - 5) (by omega)
          rwa [hRHS] at h
        rw [hRHS, hrecR n hn5, ← e1, ← e2, ← e3]
        exact hrecB n hn5
  exact main (n + 1) n (by omega)
