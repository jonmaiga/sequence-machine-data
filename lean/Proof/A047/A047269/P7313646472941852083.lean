import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(3, n)]/2+n` -/
theorem A047269.P7313646472941852083.correct : A047269.P7313646472941852083.Spec := by
  intro n
  have hx : ∀ j : ℕ, Nat.xor 3 j = 4 * (j / 4) + (3 - j % 4) := by
    intro j
    have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by
      have h := Nat.mod_lt j (show 0 < 4 by norm_num)
      omega
    apply Nat.eq_of_testBit_eq
    intro i
    change ((3 : ℕ) ^^^ j).testBit i = (4 * (j / 4) + (3 - j % 4)).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        rcases hr with hr | hr | hr | hr
        · have hj : j % 2 = 0 := by omega
          have ht : (4 * (j / 4) + (3 - j % 4)) % 2 = 1 := by omega
          simp [Nat.testBit_zero, Nat.odd_iff, hj, ht]
        · have hj : j % 2 = 1 := by omega
          have ht : (4 * (j / 4) + (3 - j % 4)) % 2 = 0 := by omega
          simp [Nat.testBit_zero, Nat.odd_iff, hj, ht]
        · have hj : j % 2 = 0 := by omega
          have ht : (4 * (j / 4) + (3 - j % 4)) % 2 = 1 := by omega
          simp [Nat.testBit_zero, Nat.odd_iff, hj, ht]
        · have hj : j % 2 = 1 := by omega
          have ht : (4 * (j / 4) + (3 - j % 4)) % 2 = 0 := by omega
          simp [Nat.testBit_zero, Nat.odd_iff, hj, ht]
    | succ i =>
        cases i with
        | zero =>
            rcases hr with hr | hr | hr | hr
            · have hj : (j / 2) % 2 = 0 := by omega
              have ht : ((4 * (j / 4) + (3 - j % 4)) / 2) % 2 = 1 := by omega
              simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hj, ht]
            · have hj : (j / 2) % 2 = 0 := by omega
              have ht : ((4 * (j / 4) + (3 - j % 4)) / 2) % 2 = 1 := by omega
              simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hj, ht]
            · have hj : (j / 2) % 2 = 1 := by omega
              have ht : ((4 * (j / 4) + (3 - j % 4)) / 2) % 2 = 0 := by omega
              simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hj, ht]
            · have hj : (j / 2) % 2 = 1 := by omega
              have ht : ((4 * (j / 4) + (3 - j % 4)) / 2) % 2 = 0 := by omega
              simp [Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hj, ht]
        | succ i =>
            have hj : j / 2 / 2 = j / 4 := by omega
            have ht : (4 * (j / 4) + (3 - j % 4)) / 2 / 2 = j / 4 := by omega
            simp [Nat.testBit_succ, hj, ht]
  have hf1 : ∀ j : ℕ, P7313646472941852083.f1 j = Nat.xor 3 j := by
    intro j
    simp only [P7313646472941852083.f1, SequenceMachineLib.memo_apply]
  have hm_p : n < P7313646472941852083.f1 (4 * ((n + 1) / 4)) := by
    rw [hf1, hx]
    omega
  have hm_not : ∀ j : ℕ, j < 4 * ((n + 1) / 4) →
      ¬ n < P7313646472941852083.f1 j := by
    intro j hj hlt
    rw [hf1, hx] at hlt
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ (n < P7313646472941852083.f1 j)) →
      Nat.count (fun j => n < P7313646472941852083.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ (n < P7313646472941852083.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ (n < P7313646472941852083.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => n < P7313646472941852083.f1 j)
      (4 * ((n + 1) / 4)) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => n < P7313646472941852083.f1 j) 0 =
      4 * ((n + 1) / 4) := by
    have h := Nat.nth_count (p := fun j => n < P7313646472941852083.f1 j) hm_p
    rw [hcount] at h
    exact h
  have ha : P7313646472941852083.a n =
      (((4 * ((n + 1) / 4) : ℕ) : ℚ) / 2 + (n : ℚ)) := by
    simp only [P7313646472941852083.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth]
  have hfloor : ⌊((n : ℚ) + 1) / 4⌋ = (((n + 1) / 4 : ℕ) : ℤ) := by
    set q := (n + 1) / 4 with hq
    have h1n : 4 * q ≤ n + 1 := by omega
    have h2n : n + 1 < 4 * q + 4 := by omega
    have h1 : (q : ℚ) ≤ ((n : ℚ) + 1) / 4 := by
      have h1q : ((4 * q : ℕ) : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast h1n
      push_cast at h1q
      linarith
    have h2 : ((n : ℚ) + 1) / 4 < (q : ℚ) + 1 := by
      have h2q : ((n + 1 : ℕ) : ℚ) < ((4 * q + 4 : ℕ) : ℚ) := by
        exact_mod_cast h2n
      push_cast at h2q
      linarith
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha]
  simp only [A047269, A047269.P17480727104788875.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  ring
