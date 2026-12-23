import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(2*n-xor(2, n+2)/4)` -/
theorem A047351.P9087346594278424518.correct : A047351.P9087346594278424518.Spec := by
  intro n
  have key : ∀ q c : ℕ, c < 4 → Nat.xor 2 (4 * q + c) = 4 * q + Nat.xor 2 c := by
    intro q c hc
    have hxlt : Nat.xor 2 c < 4 := by
      interval_cases c <;> decide
    have t0 : ∀ m : ℕ, Nat.testBit (4 * q + m) 0 = Nat.testBit m 0 := by
      intro m
      simp [Nat.testBit, (show (4 * q + m) % 2 = m % 2 by omega)]
    have t1 : ∀ m : ℕ, Nat.testBit (4 * q + m) 1 = Nat.testBit m 1 := by
      intro m
      show Nat.testBit (4 * q + m) (Nat.succ 0) = Nat.testBit m (Nat.succ 0)
      simp only [Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one]
      simp [Nat.testBit, show ((4 * q + m) / 2) % 2 = (m / 2) % 2 by omega]
    have th : ∀ (m i : ℕ), m < 4 →
        Nat.testBit (4 * q + m) (Nat.succ (Nat.succ i)) = Nat.testBit q i := by
      intro m i hm
      simp only [Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one]
      simp only [show (4 * q + m) / 2 / 2 = q by omega]
    have xb0 : Nat.testBit (Nat.xor 2 c) 0 = Nat.testBit c 0 := by
      simp [Nat.testBit_xor, (show Nat.testBit 2 0 = false by decide)]
    have xb1 : Nat.testBit (Nat.xor 2 c) 1 = !(Nat.testBit c 1) := by
      simp [Nat.testBit_xor, (show Nat.testBit 2 1 = true by decide)]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      calc Nat.testBit (Nat.xor 2 (4 * q + c)) 0
          = Nat.testBit (4 * q + c) 0 := by
            simp [Nat.testBit_xor, show Nat.testBit 2 0 = false by decide]
        _ = Nat.testBit c 0 := t0 c
        _ = Nat.testBit (Nat.xor 2 c) 0 := xb0.symm
        _ = Nat.testBit (4 * q + Nat.xor 2 c) 0 := (t0 (Nat.xor 2 c)).symm
    | succ i =>
      cases i with
      | zero =>
        calc Nat.testBit (Nat.xor 2 (4 * q + c)) 1
            = !(Nat.testBit (4 * q + c) 1) := by
              simp [Nat.testBit_xor, show Nat.testBit 2 1 = true by decide]
          _ = !(Nat.testBit c 1) := by rw [t1 c]
          _ = Nat.testBit (Nat.xor 2 c) 1 := xb1.symm
          _ = Nat.testBit (4 * q + Nat.xor 2 c) 1 := (t1 (Nat.xor 2 c)).symm
      | succ i =>
        calc Nat.testBit (Nat.xor 2 (4 * q + c)) (Nat.succ (Nat.succ i))
            = Nat.testBit (4 * q + c) (Nat.succ (Nat.succ i)) := by
              simp [Nat.testBit_xor,
                show Nat.testBit 2 (Nat.succ (Nat.succ i)) = false by
                  simp [Nat.testBit_succ]]
          _ = Nat.testBit q i := th c i hc
          _ = Nat.testBit (4 * q + Nat.xor 2 c) (Nat.succ (Nat.succ i)) :=
              (th (Nat.xor 2 c) i hxlt).symm
  have hF0 : ∀ q : ℕ, P9087346594278424518.a (4 * q) = 7 * (q : ℤ) := by
    intro q
    have hx : Nat.xor 2 (4 * q + 2) = 4 * q := by
      have h := key q 2 (by norm_num)
      rw [show Nat.xor 2 2 = 0 by decide] at h
      simpa using h
    simp only [P9087346594278424518.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hF1 : ∀ q : ℕ, P9087346594278424518.a (4 * q + 1) = 7 * (q : ℤ) + 1 := by
    intro q
    have hx : Nat.xor 2 (4 * q + 1 + 2) = 4 * q + 1 := by
      have h := key q 3 (by norm_num)
      rw [show Nat.xor 2 3 = 1 by decide, show 4 * q + 3 = 4 * q + 1 + 2 by ring] at h
      exact h
    simp only [P9087346594278424518.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hF2 : ∀ q : ℕ, P9087346594278424518.a (4 * q + 2) = 7 * (q : ℤ) + 2 := by
    intro q
    have hx : Nat.xor 2 (4 * q + 2 + 2) = 4 * (q + 1) + 2 := by
      have h := key (q + 1) 0 (by norm_num)
      rw [show Nat.xor 2 0 = 2 by decide, show 4 * (q + 1) + 0 = 4 * q + 2 + 2 by ring] at h
      exact h
    simp only [P9087346594278424518.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hF3 : ∀ q : ℕ, P9087346594278424518.a (4 * q + 3) = 7 * (q : ℤ) + 4 := by
    intro q
    have hx : Nat.xor 2 (4 * q + 3 + 2) = 4 * (q + 1) + 3 := by
      have h := key (q + 1) 1 (by norm_num)
      rw [show Nat.xor 2 1 = 3 by decide, show 4 * (q + 1) + 1 = 4 * q + 3 + 2 by ring] at h
      exact h
    simp only [P9087346594278424518.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hFrec : ∀ n : ℕ, 5 ≤ n → P9087346594278424518.a n =
      P9087346594278424518.a (n - 1) + P9087346594278424518.a (n - 4) -
        P9087346594278424518.a (n - 5) := by
    intro n hn
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
      ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), (Nat.div_add_mod n 4).symm⟩
    interval_cases r
    · simp only [Nat.add_zero]
      have e1 : 4 * q - 1 = 4 * (q - 1) + 3 := by omega
      have e4 : 4 * q - 4 = 4 * (q - 1) := by omega
      have e5 : 4 * q - 5 = 4 * (q - 2) + 3 := by omega
      rw [e1, e4, e5]
      simp only [hF0, hF1, hF2, hF3]
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        simp [Nat.cast_sub (show 1 ≤ q by omega)]
      have hc2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
        simp [Nat.cast_sub (show 2 ≤ q by omega)]
      rw [hc1, hc2]
      ring
    · have e1 : 4 * q + 1 - 1 = 4 * q := by omega
      have e4 : 4 * q + 1 - 4 = 4 * (q - 1) + 1 := by omega
      have e5 : 4 * q + 1 - 5 = 4 * (q - 1) := by omega
      rw [e1, e4, e5]
      simp only [hF0, hF1, hF2, hF3]
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        simp [Nat.cast_sub (show 1 ≤ q by omega)]
      rw [hc1]
      ring
    · have e1 : 4 * q + 2 - 1 = 4 * q + 1 := by omega
      have e4 : 4 * q + 2 - 4 = 4 * (q - 1) + 2 := by omega
      have e5 : 4 * q + 2 - 5 = 4 * (q - 1) + 1 := by omega
      rw [e1, e4, e5]
      simp only [hF0, hF1, hF2, hF3]
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        simp [Nat.cast_sub (show 1 ≤ q by omega)]
      rw [hc1]
      ring
    · have e1 : 4 * q + 3 - 1 = 4 * q + 2 := by omega
      have e4 : 4 * q + 3 - 4 = 4 * (q - 1) + 3 := by omega
      have e5 : 4 * q + 3 - 5 = 4 * (q - 1) + 2 := by omega
      rw [e1, e4, e5]
      simp only [hF0, hF1, hF2, hF3]
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        simp [Nat.cast_sub (show 1 ≤ q by omega)]
      rw [hc1]
      ring
  have hr0 : P4089173670636868111.a 0 = 0 := by
    simp [P4089173670636868111.a, SequenceMachineLib.rec_of_lt]
  have hr1 : P4089173670636868111.a 1 = 1 := by
    simp [P4089173670636868111.a, SequenceMachineLib.rec_of_lt]
  have hr2 : P4089173670636868111.a 2 = 2 := by
    simp [P4089173670636868111.a, SequenceMachineLib.rec_of_lt]
  have hr3 : P4089173670636868111.a 3 = 4 := by
    simp [P4089173670636868111.a, SequenceMachineLib.rec_of_lt]
  have hr4 : P4089173670636868111.a 4 = 7 := by
    simp [P4089173670636868111.a, SequenceMachineLib.rec_of_lt]
  have hmain : ∀ n : ℕ, P9087346594278424518.a n = P4089173670636868111.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn5 : 5 ≤ n
      · have hrec : P4089173670636868111.a n =
            P4089173670636868111.a (n - 1) + P4089173670636868111.a (n - 4) -
              P4089173670636868111.a (n - 5) := by
          have hlen : ([0, 1, 2, 4, 7] : List ℤ).length ≤ n := by
            simp
            omega
          simp only [P4089173670636868111.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
        rw [hrec, ← IH (n - 1) (by omega), ← IH (n - 4) (by omega), ← IH (n - 5) (by omega)]
        exact hFrec n hn5
      · have hnlt : n < 5 := by omega
        interval_cases n
        · have hL := hF0 0
          simp at hL
          rw [hL, hr0]
        · have hL := hF1 0
          simp at hL
          rw [hL, hr1]
        · have hL := hF2 0
          simp at hL
          rw [hL, hr2]
        · have hL := hF3 0
          simp at hL
          rw [hL, hr3]
        · have hL := hF0 1
          simp at hL
          rw [hL, hr4]
  simp only [A047351, Nat.add_sub_cancel]
  exact hmain n
