import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(record[xor(3, n)]/3+n)` -/
theorem A047391.P16426332695013765822.correct : A047391.P16426332695013765822.Spec := by
  intro n
  have hx : ∀ k r : ℕ, r < 4 → Nat.xor 3 (4 * k + r) = 4 * k + (3 - r) := by
    intro k r hr
    have hxor : Nat.xor 3 (4 * k + r) = 3 ^^^ (4 * k + r) := rfl
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hxor, Nat.testBit_xor]
    cases i with
    | zero =>
      have hm1 : (4 * k + r) % 2 = r % 2 := by omega
      have hm2 : (4 * k + (3 - r)) % 2 = (3 - r) % 2 := by omega
      simp [Nat.testBit_zero, Nat.bodd, hm1, hm2]
      interval_cases r <;> decide
    | succ i =>
      cases i with
      | zero =>
        have hd1 : (4 * k + r) / 2 = 2 * k + r / 2 := by omega
        have hd2 : (4 * k + (3 - r)) / 2 = 2 * k + (3 - r) / 2 := by omega
        have hm1 : (2 * k + r / 2) % 2 = (r / 2) % 2 := by omega
        have hm2 : (2 * k + (3 - r) / 2) % 2 = ((3 - r) / 2) % 2 := by omega
        simp [Nat.testBit_succ, Nat.testBit_zero, Nat.bodd, hd1, hd2, hm1, hm2]
        interval_cases r <;> decide
      | succ i =>
        have hd1 : (4 * k + r) / 2 / 2 = k := by omega
        have hd2 : (4 * k + (3 - r)) / 2 / 2 = k := by omega
        simp [Nat.testBit_succ, hd1, hd2]
  have hx0 : ∀ k : ℕ, Nat.xor 3 (4 * k) = 4 * k + 3 := by
    intro k
    have h := hx k 0 (by omega)
    simpa using h
  have hf : ∀ m : ℕ, P16426332695013765822.f1 m = Nat.xor 3 m := by
    intro m
    simp only [P16426332695013765822.f1, SequenceMachineLib.memo_apply]
  have hP : ∀ j : ℕ, (∀ l < j, P16426332695013765822.f1 l < P16426332695013765822.f1 j) ↔ j % 4 = 0 := by
    intro j
    obtain ⟨k, r, hr, hj⟩ : ∃ k r : ℕ, r < 4 ∧ j = 4 * k + r :=
      ⟨j / 4, j % 4, Nat.mod_lt _ (by omega), by omega⟩
    subst hj
    constructor
    · intro hjlt
      by_cases hr0 : r = 0
      · omega
      · exfalso
        have hlt := hjlt (4 * k) (by omega)
        rw [hf (4 * k), hf (4 * k + r), hx0 k, hx k r hr] at hlt
        omega
    · intro hjmod
      have hr0 : r = 0 := by omega
      have hj' : 4 * k + r = 4 * k := by omega
      rw [hj']
      intro l hl
      obtain ⟨t, s, hs, hl'⟩ : ∃ t s : ℕ, s < 4 ∧ l = 4 * t + s :=
        ⟨l / 4, l % 4, Nat.mod_lt _ (by omega), by omega⟩
      subst hl'
      rw [hf (4 * t + s), hf (4 * k), hx t s hs, hx0 k]
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => j % 4 = 0) (4 * m) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h0 : (4 * m) % 4 = 0 := by omega
      have h1 : ¬ ((4 * m + 1) % 4 = 0) := by omega
      have h2 : ¬ (((4 * m + 1) + 1) % 4 = 0) := by omega
      have h3 : ¬ ((((4 * m + 1) + 1) + 1) % 4 = 0) := by omega
      have hstep : 4 * (m + 1) = (((4 * m + 1) + 1) + 1) + 1 := by ring
      rw [hstep]
      simp [Nat.count_succ, ih, h0, h1, h2, h3]
  have hnth_q : Nat.nth (fun j => j % 4 = 0) n = 4 * n := by
    have hn0 : (4 * n) % 4 = 0 := by omega
    have h : Nat.nth (fun j => j % 4 = 0) (Nat.count (fun j => j % 4 = 0) (4 * n)) = 4 * n :=
      Nat.nth_count hn0
    rw [hcount n] at h
    exact h
  have hnth : Nat.nth (fun j => ∀ l < j, P16426332695013765822.f1 l < P16426332695013765822.f1 j) n = 4 * n := by
    simp only [hP]
    exact hnth_q
  simp only [P16426332695013765822.a, A047391, A047391.P4342711291905320168.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [SequenceMachineLib.nth_eq, hnth, hf (4 * n), hx0 n]
  have hrat : (((4 * n + 3 : ℕ) : ℚ) / 3 + (n : ℚ)) = (((4 * (n + 1) : ℤ) - 1 : ℚ) / 3 + (n : ℚ)) := by
    push_cast
    ring
  rw [hrat]
  have hncast : (n : ℚ) = ((n : ℤ) : ℚ) := by simp
  rw [hncast, Int.floor_add_intCast]
  exact add_comm _ _
