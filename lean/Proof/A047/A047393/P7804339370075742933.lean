import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(4, n)/4]` -/
theorem A047393.P7804339370075742933.correct : A047393.P7804339370075742933.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 4 j = 8 * (j / 8) + 4 + (j % 4) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((4 : ℕ) ||| j).testBit i = (8 * (j / 8) + 4 + (j % 4)).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (8 * (j / 8) + 4 + (j % 4)) % 2 = j % 2 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        cases i with
        | zero =>
            simp only [Nat.testBit_succ]
            have hmod : ((8 * (j / 8) + 4 + (j % 4)) / 2) % 2 = (j / 2) % 2 := by omega
            simp [Nat.testBit_zero, Nat.odd_iff, hmod]
        | succ i =>
            cases i with
            | zero =>
                simp only [Nat.testBit_succ]
                have hmod : (((8 * (j / 8) + 4 + (j % 4)) / 2) / 2) % 2 = 1 := by omega
                simp [Nat.testBit_zero, Nat.odd_iff, hmod]
            | succ i =>
                simp only [Nat.testBit_succ]
                have h2 : (j / 2) / 2 / 2 = j / 8 := by omega
                have h3 : ((8 * (j / 8) + 4 + (j % 4)) / 2) / 2 / 2 = j / 8 := by omega
                rw [h2, h3]
                simp
  have hp0 : ∀ j : ℕ, ((n : ℚ) < P7804339370075742933.f1 j) ↔
      4 * n < Nat.lor 4 j := by
    intro j
    simp only [P7804339370075742933.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h1 : ((4 * n : ℕ) : ℚ) < ((Nat.lor 4 j : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h1
    · intro h
      have h1 : ((4 * n : ℕ) : ℚ) < ((Nat.lor 4 j : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h1
      linarith
  have hp : ∀ j : ℕ, ((n : ℚ) < P7804339370075742933.f1 j) ↔
      4 * n < 8 * (j / 8) + 4 + (j % 4) := by
    intro j
    rw [hp0 j, hlor j]
  have hmdiv : (8 * (n / 2) + (n % 2)) / 8 = n / 2 := by omega
  have hmmod : (8 * (n / 2) + (n % 2)) % 4 = n % 2 := by omega
  have hm_p : (n : ℚ) < P7804339370075742933.f1 (8 * (n / 2) + (n % 2)) := by
    rw [hp, hmdiv, hmmod]
    omega
  have hm_not : ∀ j : ℕ, j < 8 * (n / 2) + (n % 2) →
      ¬ ((n : ℚ) < P7804339370075742933.f1 j) := by
    intro j hj hpj
    rw [hp] at hpj
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ ((n : ℚ) < P7804339370075742933.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P7804339370075742933.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P7804339370075742933.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ ((n : ℚ) < P7804339370075742933.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => (n : ℚ) < P7804339370075742933.f1 j)
      (8 * (n / 2) + (n % 2)) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => (n : ℚ) < P7804339370075742933.f1 j) 0 =
      8 * (n / 2) + (n % 2) := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P7804339370075742933.f1 j) hm_p
    rw [hcount] at h
    exact h
  have hlen0 : (0 : ℕ) < ([0, 1] : List ℕ).length := by decide
  have hlen1 : (1 : ℕ) < ([0, 1] : List ℕ).length := by decide
  have hr0 : P14045623607863787034.a 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 8) hlen0
  have hr1 : P14045623607863787034.a 1 = 1 := by
    exact SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 8) hlen1
  have hstep : ∀ m : ℕ, 2 ≤ m →
      P14045623607863787034.a m = P14045623607863787034.a (m - 2) + 8 := by
    intro m hm
    have hlen : ([0, 1] : List ℕ).length ≤ m := by simpa using hm
    have hlt : m - 2 < m := by omega
    unfold P14045623607863787034.a
    rw [SequenceMachineLib.rec_of_le [0, 1] (fun n a => a (n - 2) + 8) hlen]
    show (if m - 2 < m then SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 8) (m - 2) else 0) + 8 =
      SequenceMachineLib.rec [0, 1] (fun n a => a (n - 2) + 8) (m - 2) + 8
    rw [if_pos hlt]
  have hpair : ∀ t : ℕ, P14045623607863787034.a (2 * t) = 8 * t ∧
      P14045623607863787034.a (2 * t + 1) = 8 * t + 1 := by
    intro t
    induction t with
    | zero =>
        constructor
        · simpa using hr0
        · simpa using hr1
    | succ t ih =>
        show P14045623607863787034.a (2 * (t + 1)) = 8 * (t + 1) ∧
          P14045623607863787034.a (2 * (t + 1) + 1) = 8 * (t + 1) + 1
        constructor
        · have hidx : 2 * (t + 1) = 2 * t + 2 := by ring
          rw [hidx, hstep (2 * t + 2) (by omega)]
          have hsub : 2 * t + 2 - 2 = 2 * t := by omega
          rw [hsub, ih.1]
          omega
        · have hidx : 2 * (t + 1) + 1 = 2 * t + 1 + 2 := by ring
          rw [hidx, hstep (2 * t + 1 + 2) (by omega)]
          have hsub : 2 * t + 1 + 2 - 2 = 2 * t + 1 := by omega
          rw [hsub, ih.2]
          omega
  have hrec : ∀ m : ℕ, P14045623607863787034.a m = 8 * (m / 2) + (m % 2) := by
    intro m
    have hcases : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hpm := (hpair (m / 2)).1
      rw [← hm_eq] at hpm
      rw [hpm, h0, add_zero]
    · have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have hpm := (hpair (m / 2)).2
      rw [← hm_eq] at hpm
      rw [hpm, h1]
  have ha : P7804339370075742933.a n = 8 * (n / 2) + (n % 2) := by
    simp only [P7804339370075742933.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  simp only [A047393, Nat.add_sub_cancel]
  rw [ha, hrec n]
