import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(1, n)]+2*n` -/
theorem A047233.P17703691734390789497.correct : A047233.P17703691734390789497.Spec := by
  show ∀ n, (P17703691734390789497.a n : ℤ) = A047233 (n + 1)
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
  have hpow : n < (1 ^^^ (n + n % 2)) := by
    rw [hx]
    have hmpar : (n + n % 2) % 2 = 0 := by omega
    rw [if_pos hmpar]
    omega
  have h_before : ∀ j : ℕ, j < n + n % 2 → ¬ n < (1 ^^^ j) := by
    intro j hj
    rw [hx]
    by_cases hjp : j % 2 = 0
    · rw [if_pos hjp]
      omega
    · rw [if_neg hjp]
      omega
  have hcount : Nat.count (fun j : ℕ => n < (1 ^^^ j)) (n + n % 2) = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => n < (1 ^^^ j))
        (Finset.range (n + n % 2)) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact absurd hj.2 (h_before j hj.1)
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => n < (1 ^^^ j)) 0 = n + n % 2 := by
    have h := Nat.nth_count (p := fun j : ℕ => n < (1 ^^^ j)) hpow
    rw [hcount] at h
    exact h
  have ha_eq : P17703691734390789497.a n = n + n % 2 + 2 * n := by
    show SequenceMachineLib.nth (fun j => n < P17703691734390789497.f1 j) 0 + 2 * n = n + n % 2 + 2 * n
    rw [SequenceMachineLib.nth_eq]
    show Nat.nth (fun j : ℕ => n < (1 ^^^ j)) 0 + 2 * n = n + n % 2 + 2 * n
    rw [hnth]
  have hb : ∀ m : ℕ, A047233.P16963656262737619274.a m = ((3 * m + m % 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have h0 := SequenceMachineLib.rec_of_lt [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
      show SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) 0 = ((3 * 0 + 0 % 2 : ℕ) : ℤ)
      rw [h0]
      simp
    | succ m IH =>
      have hrec := SequenceMachineLib.rec_of_le [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := m + 1) (by simp)
      have hm : m < m + 1 := by omega
      have IHrec : SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) m = ((3 * m + m % 2 : ℕ) : ℤ) := IH
      show SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (m + 1) = ((3 * (m + 1) + (m + 1) % 2 : ℕ) : ℤ)
      rw [hrec]
      simp only [Nat.add_sub_cancel]
      rw [if_pos hm, IHrec]
      omega
  rw [ha_eq]
  have hA : A047233 (n + 1) = A047233.P16963656262737619274.a n := by
    simp [A047233]
  rw [hA, hb n]
  push_cast
  ring
