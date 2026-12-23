import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(2*n+1-xor(1, n)/4)` -/
theorem A047297.P15248721382960306528.correct : A047297.P15248721382960306528.Spec := by
  intro n
  have hxor_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    change (1 ^^^ (2 * k)) = 2 * k + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor]
      simp [Nat.testBit, show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega] <;> omega
    | succ i =>
      rw [Nat.testBit_xor]
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_succ, h1, h2]
  have hxor_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    change (1 ^^^ (2 * k + 1)) = 2 * k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor]
      simp [Nat.testBit, show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega] <;> omega
    | succ i =>
      rw [Nat.testBit_xor]
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k) / 2 = k := by omega
      simp [Nat.testBit_succ, h1, h2]
  have hf0 : ∀ m : ℕ, P15248721382960306528.a (4 * m) = 7 * (m : ℤ) := by
    intro m
    have hx : Nat.xor 1 (4 * m) = 4 * m + 1 := by
      have h := hxor_even (2 * m)
      have e1 : 2 * (2 * m) + 1 = 4 * m + 1 := by ring
      have e2 : 2 * (2 * m) = 4 * m := by ring
      rw [e1, e2] at h
      exact h
    simp only [P15248721382960306528.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf1 : ∀ m : ℕ, P15248721382960306528.a (4 * m + 1) = 7 * (m : ℤ) + 3 := by
    intro m
    have hx : Nat.xor 1 (4 * m + 1) = 4 * m := by
      have h := hxor_odd (2 * m)
      have e1 : 2 * (2 * m) + 1 = 4 * m + 1 := by ring
      have e2 : 2 * (2 * m) = 4 * m := by ring
      rw [e1, e2] at h
      exact h
    simp only [P15248721382960306528.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf2 : ∀ m : ℕ, P15248721382960306528.a (4 * m + 2) = 7 * (m : ℤ) + 4 := by
    intro m
    have hx : Nat.xor 1 (4 * m + 2) = 4 * m + 3 := by
      have h := hxor_even (2 * m + 1)
      have e1 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by ring
      have e2 : 2 * (2 * m + 1) = 4 * m + 2 := by ring
      rw [e1, e2] at h
      exact h
    simp only [P15248721382960306528.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf3 : ∀ m : ℕ, P15248721382960306528.a (4 * m + 3) = 7 * (m : ℤ) + 6 := by
    intro m
    have hx : Nat.xor 1 (4 * m + 3) = 4 * m + 2 := by
      have h := hxor_odd (2 * m + 1)
      have e1 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by ring
      have e2 : 2 * (2 * m + 1) = 4 * m + 2 := by ring
      rw [e1, e2] at h
      exact h
    simp only [P15248721382960306528.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hfa0 : P15248721382960306528.a 0 = 0 := by simpa using hf0 0
  have hfa1 : P15248721382960306528.a 1 = 3 := by simpa using hf1 0
  have hfa2 : P15248721382960306528.a 2 = 4 := by simpa using hf2 0
  have hfa3 : P15248721382960306528.a 3 = 6 := by simpa using hf3 0
  have hfa4 : P15248721382960306528.a 4 = 7 := by simpa using hf0 1
  have hb0 : P6545727981941344053.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([0, 3, 4, 6, 7] : List ℤ).length := by decide
    simp only [P6545727981941344053.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb1 : P6545727981941344053.a 1 = 3 := by
    have hlt : (1 : ℕ) < ([0, 3, 4, 6, 7] : List ℤ).length := by decide
    simp only [P6545727981941344053.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb2 : P6545727981941344053.a 2 = 4 := by
    have hlt : (2 : ℕ) < ([0, 3, 4, 6, 7] : List ℤ).length := by decide
    simp only [P6545727981941344053.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb3 : P6545727981941344053.a 3 = 6 := by
    have hlt : (3 : ℕ) < ([0, 3, 4, 6, 7] : List ℤ).length := by decide
    simp only [P6545727981941344053.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb4 : P6545727981941344053.a 4 = 7 := by
    have hlt : (4 : ℕ) < ([0, 3, 4, 6, 7] : List ℤ).length := by decide
    simp only [P6545727981941344053.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hbrec : ∀ n : ℕ, 5 ≤ n → P6545727981941344053.a n =
      P6545727981941344053.a (n - 1) + P6545727981941344053.a (n - 4) -
        P6545727981941344053.a (n - 5) := by
    intro n hn
    have hlen : ([0, 3, 4, 6, 7] : List ℤ).length ≤ n := by simpa using hn
    simp only [P6545727981941344053.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hf_rec : ∀ n : ℕ, 5 ≤ n → P15248721382960306528.a n =
      P15248721382960306528.a (n - 1) + P15248721382960306528.a (n - 4) -
        P15248721382960306528.a (n - 5) := by
    intro n hn
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have hm : 2 ≤ n / 4 := by omega
      have fn : P15248721382960306528.a n = 7 * ((n / 4 : ℕ) : ℤ) := by
        have h1 := hf0 (n / 4)
        rwa [show 4 * (n / 4) = n by omega] at h1
      have f1 : P15248721382960306528.a (n - 1) = 7 * ((n / 4 - 1 : ℕ) : ℤ) + 6 := by
        have h1 := hf3 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) + 3 = n - 1 by omega] at h1
      have f4 : P15248721382960306528.a (n - 4) = 7 * ((n / 4 - 1 : ℕ) : ℤ) := by
        have h1 := hf0 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) = n - 4 by omega] at h1
      have f5 : P15248721382960306528.a (n - 5) = 7 * ((n / 4 - 2 : ℕ) : ℤ) + 6 := by
        have h1 := hf3 (n / 4 - 2)
        rwa [show 4 * (n / 4 - 2) + 3 = n - 5 by omega] at h1
      rw [fn, f1, f4, f5]
      omega
    · have hm : 1 ≤ n / 4 := by omega
      have fn : P15248721382960306528.a n = 7 * ((n / 4 : ℕ) : ℤ) + 3 := by
        have h1 := hf1 (n / 4)
        rwa [show 4 * (n / 4) + 1 = n by omega] at h1
      have f1 : P15248721382960306528.a (n - 1) = 7 * ((n / 4 : ℕ) : ℤ) := by
        have h1 := hf0 (n / 4)
        rwa [show 4 * (n / 4) = n - 1 by omega] at h1
      have f4 : P15248721382960306528.a (n - 4) = 7 * ((n / 4 - 1 : ℕ) : ℤ) + 3 := by
        have h1 := hf1 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) + 1 = n - 4 by omega] at h1
      have f5 : P15248721382960306528.a (n - 5) = 7 * ((n / 4 - 1 : ℕ) : ℤ) := by
        have h1 := hf0 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) = n - 5 by omega] at h1
      rw [fn, f1, f4, f5]
      omega
    · have hm : 1 ≤ n / 4 := by omega
      have fn : P15248721382960306528.a n = 7 * ((n / 4 : ℕ) : ℤ) + 4 := by
        have h1 := hf2 (n / 4)
        rwa [show 4 * (n / 4) + 2 = n by omega] at h1
      have f1 : P15248721382960306528.a (n - 1) = 7 * ((n / 4 : ℕ) : ℤ) + 3 := by
        have h1 := hf1 (n / 4)
        rwa [show 4 * (n / 4) + 1 = n - 1 by omega] at h1
      have f4 : P15248721382960306528.a (n - 4) = 7 * ((n / 4 - 1 : ℕ) : ℤ) + 4 := by
        have h1 := hf2 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) + 2 = n - 4 by omega] at h1
      have f5 : P15248721382960306528.a (n - 5) = 7 * ((n / 4 - 1 : ℕ) : ℤ) + 3 := by
        have h1 := hf1 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) + 1 = n - 5 by omega] at h1
      rw [fn, f1, f4, f5]
      omega
    · have hm : 1 ≤ n / 4 := by omega
      have fn : P15248721382960306528.a n = 7 * ((n / 4 : ℕ) : ℤ) + 6 := by
        have h1 := hf3 (n / 4)
        rwa [show 4 * (n / 4) + 3 = n by omega] at h1
      have f1 : P15248721382960306528.a (n - 1) = 7 * ((n / 4 : ℕ) : ℤ) + 4 := by
        have h1 := hf2 (n / 4)
        rwa [show 4 * (n / 4) + 2 = n - 1 by omega] at h1
      have f4 : P15248721382960306528.a (n - 4) = 7 * ((n / 4 - 1 : ℕ) : ℤ) + 6 := by
        have h1 := hf3 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) + 3 = n - 4 by omega] at h1
      have f5 : P15248721382960306528.a (n - 5) = 7 * ((n / 4 - 1 : ℕ) : ℤ) + 4 := by
        have h1 := hf2 (n / 4 - 1)
        rwa [show 4 * (n / 4 - 1) + 2 = n - 5 by omega] at h1
      rw [fn, f1, f4, f5]
      omega
  have hmain : ∀ n : ℕ, P15248721382960306528.a n = P6545727981941344053.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [hfa0, hfa1, hfa2, hfa3, hfa4, hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        rw [hbrec n hn5, hf_rec n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega),
          ih (n - 5) (by omega)]
  rw [hmain n]
  show P6545727981941344053.a n = P6545727981941344053.a (n + 1 - 1)
  simp
