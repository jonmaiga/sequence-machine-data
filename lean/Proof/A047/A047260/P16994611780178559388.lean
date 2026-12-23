import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[2*xor(1, n)]+n` -/
theorem A047260.P16994611780178559388.correct : A047260.P16994611780178559388.Spec := by
  show ∀ n, (P16994611780178559388.a n : ℤ) = A047260 (n + 1)
  have key : ∀ n, P13222535487743843889.a n = n + 2 * ((n + 2) / 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [P13222535487743843889.a, SequenceMachineLib.rec_of_lt] <;> norm_num
      · push_neg at hn
        have hge : ([0, 1, 4, 5] : List ℕ).length ≤ n := by
          show 4 ≤ n
          exact hn
        show SequenceMachineLib.rec [0, 1, 4, 5] (fun n a => a (n - 4) + 6) n = n + 2 * ((n + 2) / 4)
        rw [SequenceMachineLib.rec_of_le _ _ hge]
        show (if n - 4 < n then SequenceMachineLib.rec [0, 1, 4, 5] (fun n a => a (n - 4) + 6) (n - 4) else 0) + 6 = n + 2 * ((n + 2) / 4)
        rw [if_pos (by omega : n - 4 < n)]
        show P13222535487743843889.a (n - 4) + 6 = n + 2 * ((n + 2) / 4)
        rw [IH (n - 4) (by omega)]
        omega
  intro n
  have heven : ∀ k : ℕ, (1 ^^^ (2 * k)) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp
    | succ i =>
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [Nat.testBit_xor]
      simp [Nat.testBit_succ, h1, h2]
  have hodd : ∀ k : ℕ, (1 ^^^ (2 * k + 1)) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp
      omega
    | succ i =>
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [Nat.testBit_xor]
      simp [Nat.testBit_succ, h1, h2]
  have hx : ∀ j : ℕ, (1 ^^^ j) = if j % 2 = 0 then j + 1 else j - 1 := by
    intro j
    by_cases hj : j % 2 = 0
    · rw [if_pos hj]
      have hrep : j = 2 * (j / 2) := by omega
      rw [hrep]
      exact heven (j / 2)
    · rw [if_neg hj]
      have hrep : j = 2 * (j / 2) + 1 := by omega
      rw [hrep, hodd]
      omega
  have hpow : n < 2 * (1 ^^^ (2 * ((n + 2) / 4))) := by
    rw [hx]
    have hmpar : (2 * ((n + 2) / 4)) % 2 = 0 := by omega
    rw [if_pos hmpar]
    omega
  have h_before : ∀ j : ℕ, j < 2 * ((n + 2) / 4) → ¬ n < 2 * (1 ^^^ j) := by
    intro j hj
    rw [hx]
    by_cases hjp : j % 2 = 0
    · rw [if_pos hjp]
      omega
    · rw [if_neg hjp]
      omega
  have hcount : Nat.count (fun j : ℕ => n < 2 * (1 ^^^ j)) (2 * ((n + 2) / 4)) = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => n < 2 * (1 ^^^ j))
        (Finset.range (2 * ((n + 2) / 4))) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact absurd hj.2 (h_before j hj.1)
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => n < 2 * (1 ^^^ j)) 0 = 2 * ((n + 2) / 4) := by
    have h := Nat.nth_count (p := fun j : ℕ => n < 2 * (1 ^^^ j)) hpow
    rw [hcount] at h
    exact h
  have ha_eq : P16994611780178559388.a n = 2 * ((n + 2) / 4) + n := by
    show SequenceMachineLib.nth (fun j => n < P16994611780178559388.f1 j) 0 + n = 2 * ((n + 2) / 4) + n
    rw [SequenceMachineLib.nth_eq]
    show Nat.nth (fun j : ℕ => n < 2 * (1 ^^^ j)) 0 + n = 2 * ((n + 2) / 4) + n
    rw [hnth]
  rw [ha_eq]
  show ((2 * ((n + 2) / 4) + n : ℕ) : ℤ) = ((P13222535487743843889.a n : ℕ) : ℤ)
  rw [key n]
  push_cast
  ring
