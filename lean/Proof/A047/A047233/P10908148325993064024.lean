import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(1, n)/3]` -/
theorem A047233.P10908148325993064024.correct : A047233.P10908148325993064024.Spec := by
  intro n
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ^^^ (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, h1, h2]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hd1 : (2 * k) / 2 = k := by omega
        have hd2 : (2 * k + 1) / 2 = k := by omega
        rw [hd1, hd2]
        simp
  have hx_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ^^^ (2 * k + 1)).testBit i = (2 * k).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        have h2 : (2 * k) % 2 = 0 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, h1, h2]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hd1 : (2 * k + 1) / 2 = k := by omega
        have hd2 : (2 * k) / 2 = k := by omega
        rw [hd1, hd2]
        simp
  have hf1 : ∀ j : ℕ, P10908148325993064024.f1 j =
      ((Nat.xor 1 j : ℕ) : ℚ) / 3 := by
    intro j
    simp only [P10908148325993064024.f1, SequenceMachineLib.memo_apply]
  have hiff : ∀ j : ℕ, (n : ℚ) < P10908148325993064024.f1 j ↔
      3 * n < Nat.xor 1 j := by
    intro j
    constructor
    · intro hlt
      rw [hf1 j] at hlt
      have hq : ((3 * n : ℕ) : ℚ) < ((Nat.xor 1 j : ℕ) : ℚ) := by
        push_cast
        push_cast at hlt
        linarith
      exact_mod_cast hq
    · intro hnat
      rw [hf1 j]
      have hq : ((3 * n : ℕ) : ℚ) < ((Nat.xor 1 j : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq
      linarith
  have hm_even : ∃ k : ℕ, 3 * n + n % 2 = 2 * k := by
    by_cases hpar : n % 2 = 0
    · refine ⟨3 * (n / 2), by omega⟩
    · have hpar1 : n % 2 = 1 := by omega
      refine ⟨3 * (n / 2) + 2, by omega⟩
  have hm_p : (n : ℚ) < P10908148325993064024.f1 (3 * n + n % 2) := by
    rw [hiff (3 * n + n % 2)]
    obtain ⟨k, hk⟩ := hm_even
    rw [hk, hx_even k]
    omega
  have hm_not : ∀ j : ℕ, j < 3 * n + n % 2 →
      ¬ (n : ℚ) < P10908148325993064024.f1 j := by
    intro j hj hlt
    have hnat : 3 * n < Nat.xor 1 j := (hiff j).mp hlt
    by_cases hpar : j % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 2 * k := ⟨j / 2, by omega⟩
      rw [hk, hx_even k] at hnat
      omega
    · have hpar1 : j % 2 = 1 := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      rw [hk, hx_odd k] at hnat
      omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ ((n : ℚ) < P10908148325993064024.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P10908148325993064024.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P10908148325993064024.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ ((n : ℚ) < P10908148325993064024.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => (n : ℚ) < P10908148325993064024.f1 j)
      (3 * n + n % 2) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => (n : ℚ) < P10908148325993064024.f1 j) 0 =
      3 * n + n % 2 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P10908148325993064024.f1 j) hm_p
    rw [hcount] at h
    exact h
  have ha : P10908148325993064024.a n = 3 * n + n % 2 := by
    simp only [P10908148325993064024.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have ha0 : P16963656262737619274.a 0 = 0 := by
    simp [P16963656262737619274.a, SequenceMachineLib.rec_of_lt]
  have ha_succ : ∀ n : ℕ, P16963656262737619274.a (n + 1) =
      6 * ((n : ℤ) + 2) - P16963656262737619274.a n - 8 := by
    intro n
    simp [P16963656262737619274.a, SequenceMachineLib.rec_of_le]; ring_nf
  have hseq : ∀ n : ℕ, ((3 * n + n % 2 : ℕ) : ℤ) =
      P16963656262737619274.a n := by
    intro n
    induction n with
    | zero => rw [ha0]; norm_num
    | succ n ih =>
        show ((3 * (n + 1) + (n + 1) % 2 : ℕ) : ℤ) =
          P16963656262737619274.a (n + 1)
        rw [ha_succ n, ← ih]
        by_cases hpar : n % 2 = 0
        · have h1 : (n + 1) % 2 = 1 := by omega
          rw [hpar, h1]
          push_cast
          ring
        · have hpar1 : n % 2 = 1 := by omega
          have h1 : (n + 1) % 2 = 0 := by omega
          rw [hpar1, h1]
          push_cast
          ring
  rw [ha]
  simp only [A047233, Nat.add_sub_cancel]
  exact hseq n
