import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(1, 7*n+1)/4)` -/
theorem A047297.P4838176853650000653.correct : A047297.P4838176853650000653.Spec := by
  intro n
  have xor_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k) / 2 = k by omega]
      have ht2 : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have xor_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
      have ht2 : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ, show (2 * k) / 2 = k by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hf0 : ∀ t : ℕ, P4838176853650000653.a (4 * t) = 7 * (t : ℤ) := by
    intro t
    have hx : Nat.xor 1 (7 * (4 * t) + 1) = 2 * (14 * t) := by
      rw [show 7 * (4 * t) + 1 = 2 * (14 * t) + 1 by ring]
      exact xor_odd (14 * t)
    simp only [P4838176853650000653.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hf1 : ∀ t : ℕ, P4838176853650000653.a (4 * t + 1) = 7 * (t : ℤ) + 3 := by
    intro t
    have hx : Nat.xor 1 (7 * (4 * t + 1) + 1) = 2 * (14 * t + 4) + 1 := by
      rw [show 7 * (4 * t + 1) + 1 = 2 * (14 * t + 4) by ring]
      exact xor_even (14 * t + 4)
    simp only [P4838176853650000653.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hf2 : ∀ t : ℕ, P4838176853650000653.a (4 * t + 2) = 7 * (t : ℤ) + 4 := by
    intro t
    have hx : Nat.xor 1 (7 * (4 * t + 2) + 1) = 2 * (14 * t + 7) := by
      rw [show 7 * (4 * t + 2) + 1 = 2 * (14 * t + 7) + 1 by ring]
      exact xor_odd (14 * t + 7)
    simp only [P4838176853650000653.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hf3 : ∀ t : ℕ, P4838176853650000653.a (4 * t + 3) = 7 * (t : ℤ) + 6 := by
    intro t
    have hx : Nat.xor 1 (7 * (4 * t + 3) + 1) = 2 * (14 * t + 11) + 1 := by
      rw [show 7 * (4 * t + 3) + 1 = 2 * (14 * t + 11) by ring]
      exact xor_even (14 * t + 11)
    simp only [P4838176853650000653.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hf0v : P4838176853650000653.a 0 = 0 := by simpa using hf0 0
  have hf1v : P4838176853650000653.a 1 = 3 := by simpa using hf1 0
  have hf2v : P4838176853650000653.a 2 = 4 := by simpa using hf2 0
  have hf3v : P4838176853650000653.a 3 = 6 := by simpa using hf3 0
  have hf4v : P4838176853650000653.a 4 = 7 := by simpa using hf0 1
  have hb0 : P6545727981941344053.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb1 : P6545727981941344053.a 1 = 3 :=
    SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb2 : P6545727981941344053.a 2 = 4 :=
    SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb3 : P6545727981941344053.a 3 = 6 :=
    SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb4 : P6545727981941344053.a 4 = 7 :=
    SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb_rec : ∀ m : ℕ, 5 ≤ m →
      P6545727981941344053.a m =
        P6545727981941344053.a (m - 1) + P6545727981941344053.a (m - 4) -
          P6545727981941344053.a (m - 5) := by
    intro m hm
    have hlen : ([0, 3, 4, 6, 7] : List ℤ).length ≤ m := by
      simpa using hm
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
    have h1 : m - 1 < m := by omega
    have h4 : m - 4 < m := by omega
    have h5 : m - 5 < m := by omega
    simpa [P6545727981941344053.a, h1, h4, h5] using h
  have hA : ∀ m : ℕ, A047297 (m + 1) = P6545727981941344053.a m := by
    intro m
    simp [A047297]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ih' : ∀ m : ℕ, m < n →
        P4838176853650000653.a m = P6545727981941344053.a m := by
      intro m hm
      have h := ih m hm
      rw [hA m] at h
      exact h
    rw [hA n]
    by_cases hn5 : 5 ≤ n
    · rw [hb_rec n hn5, ← ih' (n - 1) (by omega), ← ih' (n - 4) (by omega),
        ← ih' (n - 5) (by omega)]
      have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
        have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
        omega
      rcases hr with hr | hr | hr | hr
      · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
        have hk2 : 2 ≤ k := by omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have e1 : n - 1 = 4 * (j + 1) + 3 := by omega
        have e4 : n - 4 = 4 * (j + 1) := by omega
        have e5 : n - 5 = 4 * j + 3 := by omega
        rw [e1, e4, e5, hk]
        simp only [hf0, hf1, hf2, hf3]
        push_cast
        ring
      · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
        have hk1 : 1 ≤ k := by omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e1 : n - 1 = 4 * (j + 1) := by omega
        have e4 : n - 4 = 4 * j + 1 := by omega
        have e5 : n - 5 = 4 * j := by omega
        rw [e1, e4, e5, hk]
        simp only [hf0, hf1, hf2, hf3]
        push_cast
        ring
      · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
        have hk1 : 1 ≤ k := by omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e1 : n - 1 = 4 * (j + 1) + 1 := by omega
        have e4 : n - 4 = 4 * j + 2 := by omega
        have e5 : n - 5 = 4 * j + 1 := by omega
        rw [e1, e4, e5, hk]
        simp only [hf0, hf1, hf2, hf3]
        push_cast
        ring
      · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
        have hk1 : 1 ≤ k := by omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e1 : n - 1 = 4 * (j + 1) + 2 := by omega
        have e4 : n - 4 = 4 * j + 3 := by omega
        have e5 : n - 5 = 4 * j + 2 := by omega
        rw [e1, e4, e5, hk]
        simp only [hf0, hf1, hf2, hf3]
        push_cast
        ring
    · have hn : n < 5 := by omega
      interval_cases n <;>
        simp only [hf0v, hf1v, hf2v, hf3v, hf4v, hb0, hb1, hb2, hb3, hb4]
