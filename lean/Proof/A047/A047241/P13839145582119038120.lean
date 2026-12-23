import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n%2+n)/3]` -/
theorem A047241.P13839145582119038120.correct : A047241.P13839145582119038120.Spec := by
  intro n
  have hb0 : A047241.P5476610723129142598.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0)
      (by show (0 : ℕ) < 1; omega)
    simpa [A047241.P5476610723129142598.a] using h
  have hb_eq : ∀ m, A047241.P5476610723129142598.a m =
      3 * (m : ℤ) + 1 - ((m % 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
        rw [hb0]
        simp
    | succ m ih =>
        have hstep := SequenceMachineLib.rec_of_le [1]
          (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := m + 1)
          (by show (1 : ℕ) ≤ m + 1; omega)
        simp only [A047241.P5476610723129142598.a] at ih ⊢
        have hm : m < m + 1 := by omega
        simp [hm] at hstep
        rw [hstep, ih]
        push_cast
        omega
  have hf1 : ∀ j, P13839145582119038120.f1 j =
      ((j % 2 + j : ℕ) : ℚ) / 3 := by
    intro j
    simp only [P13839145582119038120.f1, SequenceMachineLib.memo_apply]
  have hiff : ∀ j, ((n : ℚ) < P13839145582119038120.f1 j) ↔
      3 * n < j + j % 2 := by
    intro j
    rw [hf1 j]
    constructor
    · intro h
      have h2 : (3 : ℚ) * (n : ℚ) < ((j % 2 + j : ℕ) : ℚ) := by linarith
      have h3 : 3 * n < j % 2 + j := by exact_mod_cast h2
      omega
    · intro h
      have h2 : ((3 * n : ℕ) : ℚ) < ((j + j % 2 : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h2
      push_cast
      linarith
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  set k := 3 * n + 1 - n % 2 with hk
  have hp_k : (fun j => (n : ℚ) < P13839145582119038120.f1 j) k := by
    show (n : ℚ) < P13839145582119038120.f1 k
    rw [hiff k, hk]
    rcases hpar with hn | hn <;> omega
  have hp_min : ∀ j, j < k → ¬ (n : ℚ) < P13839145582119038120.f1 j := by
    intro j hj
    rw [hiff j]
    rcases hpar with hn | hn <;> omega
  have hcount : Nat.count (fun j => (n : ℚ) < P13839145582119038120.f1 j) k = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro m hm
    rw [Finset.mem_range] at hm
    exact hp_min m hm
  have ha : P13839145582119038120.a n = k := by
    simp only [P13839145582119038120.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    have h : Nat.nth (fun j => (n : ℚ) < P13839145582119038120.f1 j)
        (Nat.count (fun j => (n : ℚ) < P13839145582119038120.f1 j) k) = k :=
      Nat.nth_count hp_k
    rw [hcount] at h
    exact h
  rw [ha]
  simp only [A047241, Nat.add_sub_cancel]
  rw [hb_eq n, hk]
  have hle : n % 2 ≤ 3 * n + 1 := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring
