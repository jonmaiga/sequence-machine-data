import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(6, n)-6]` -/
theorem A047393.P13300691212475026627.correct : A047393.P13300691212475026627.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 6 j = 8 * (j / 8) + (j % 2) + 6 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((6 : ℕ) ||| j).testBit i = (8 * (j / 8) + (j % 2) + 6).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have h6 : (6 : ℕ).testBit 0 = false := by decide
        have hmod : (8 * (j / 8) + (j % 2) + 6) % 2 = j % 2 := by omega
        simp [h6, Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        cases i with
        | zero =>
            have h6 : (6 : ℕ).testBit 1 = true := by decide
            have hmod : ((8 * (j / 8) + (j % 2) + 6) / 2) % 2 = 1 := by omega
            simp [h6, Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hmod]
        | succ i =>
            cases i with
            | zero =>
                have h6 : (6 : ℕ).testBit 2 = true := by decide
                have hmod : (((8 * (j / 8) + (j % 2) + 6) / 2) / 2) % 2 = 1 := by omega
                simp [h6, Nat.testBit_succ, Nat.testBit_zero, Nat.odd_iff, hmod]
            | succ i =>
                have h6 : (6 : ℕ).testBit (i + 3) = false := by simp [Nat.testBit_succ]
                have hdivR : (8 * (j / 8) + (j % 2) + 6) / 2 / 2 / 2 = j / 8 := by omega
                have hdivL : j / 2 / 2 / 2 = j / 8 := by omega
                simp [Nat.testBit_succ, h6, hdivR, hdivL]
  have hf : ∀ j : ℕ, P13300691212475026627.f1 j =
      8 * (((j / 8 : ℕ) : ℤ)) + (((j % 2 : ℕ) : ℤ)) := by
    intro j
    simp only [P13300691212475026627.f1, SequenceMachineLib.memo_apply]
    rw [hlor j]
    push_cast
    ring
  have hf_le : ∀ j : ℕ, P13300691212475026627.f1 j ≤ (j : ℤ) := by
    intro j
    rw [hf j]
    have hnat : 8 * (j / 8) + (j % 2) ≤ j := by omega
    exact_mod_cast hnat
  have hf_of : ∀ {j : ℕ}, j % 8 < 2 → P13300691212475026627.f1 j = (j : ℤ) := by
    intro j hj
    rw [hf j]
    have hnat : 8 * (j / 8) + (j % 2) = j := by omega
    exact_mod_cast hnat
  have hpred : ∀ j : ℕ, (∀ l < j, P13300691212475026627.f1 l < P13300691212475026627.f1 j) ↔ j % 8 < 2 := by
    intro j
    constructor
    · intro h
      by_contra hj
      push_neg at hj
      have hf_l0 : P13300691212475026627.f1 (8 * (j / 8) + 1) =
          (((8 * (j / 8) + 1 : ℕ) : ℤ)) := hf_of (by omega)
      have hf_j_le : P13300691212475026627.f1 j ≤ (((8 * (j / 8) + 1 : ℕ) : ℤ)) := by
        rw [hf j]
        have hnat : 8 * (j / 8) + (j % 2) ≤ 8 * (j / 8) + 1 := by omega
        exact_mod_cast hnat
      have hlt := h (8 * (j / 8) + 1) (by omega)
      rw [hf_l0] at hlt
      linarith
    · intro hj l hl
      rw [hf_of hj]
      have hle := hf_le l
      have hlj : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      linarith
  have hcount_formula : ∀ m : ℕ, Nat.count (fun j => j % 8 < 2) m =
      2 * (m / 8) + min (m % 8) 2 := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        rw [Nat.count_succ, ih]
        by_cases hm : m % 8 < 2
        · simp [hm]
          omega
        · simp [hm]
          omega
  have hm_p : (8 * (n / 2) + (n % 2)) % 8 < 2 := by omega
  have hnth_val : SequenceMachineLib.nth
      (fun j => ∀ l < j, P13300691212475026627.f1 l < P13300691212475026627.f1 j) n =
      8 * (n / 2) + (n % 2) := by
    have hfun : (fun j => ∀ l < j, P13300691212475026627.f1 l < P13300691212475026627.f1 j) =
        (fun j => j % 8 < 2) := by
      funext j
      exact propext (hpred j)
    simp only [SequenceMachineLib.nth_eq, hfun]
    have hcount_m : Nat.count (fun j => j % 8 < 2) (8 * (n / 2) + (n % 2)) = n := by
      rw [hcount_formula]
      omega
    have h := Nat.nth_count (p := fun j => j % 8 < 2) hm_p
    rw [hcount_m] at h
    exact h
  have hb : ∀ k : ℕ, P14045623607863787034.a k = 8 * (k / 2) + (k % 2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        have hb0 : P14045623607863787034.a 0 = 0 :=
          SequenceMachineLib.rec_of_lt (n := 0) [0, 1] (fun n a => a (n - 2) + 8) (by decide)
        have hb1 : P14045623607863787034.a 1 = 1 :=
          SequenceMachineLib.rec_of_lt (n := 1) [0, 1] (fun n a => a (n - 2) + 8) (by decide)
        rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
        · simp [hb0]
        · simp [hb1]
        · have hstep : P14045623607863787034.a k = P14045623607863787034.a (k - 2) + 8 := by
            simp only [P14045623607863787034.a]
            rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hk)]
            have hlt : k - 2 < k := by omega
            simp [hlt]
          rw [hstep, ih (k - 2) (by omega)]
          omega
  simp only [P13300691212475026627.a, SequenceMachineLib.memo_apply]
  rw [hnth_val, hf_of hm_p]
  have hR : A047393 (n + 1) = (((P14045623607863787034.a n : ℕ) : ℤ)) := by
    simp [A047393]
  rw [hR, hb n]
