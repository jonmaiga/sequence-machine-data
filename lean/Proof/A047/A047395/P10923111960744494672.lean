import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*comp[2*or(1, n)]` -/
theorem A047395.P10923111960744494672.correct : A047395.P10923111960744494672.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hf1 : ∀ j : ℕ, P10923111960744494672.f1 j = 4 * (j / 2) + 2 := by
    intro j
    simp only [P10923111960744494672.f1, SequenceMachineLib.memo_apply]
    rw [hlor]
    omega
  have hp_iff : ∀ x : ℕ, (∀ j, P10923111960744494672.f1 j ≠ x) ↔ x % 4 ≠ 2 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 2)
      rw [hf1]
      omega
    · intro hx j
      rw [hf1]
      omega
  have ha_eq : ∀ k : ℕ, P10923111960744494672.a k =
      2 * Nat.nth (fun x => ∀ j, P10923111960744494672.f1 j ≠ x) k := by
    intro k
    simp only [P10923111960744494672.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P10923111960744494672.f1 j ≠ x) m = m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 2
      · have hpm : ¬ ∀ j, P10923111960744494672.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P10923111960744494672.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P10923111960744494672.f1 j ≠ (n + (n + 1) / 3) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P10923111960744494672.f1 j ≠ x)
      (n + (n + 1) / 3) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P10923111960744494672.f1 j ≠ x) n =
      n + (n + 1) / 3 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P10923111960744494672.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hb : ∀ k : ℕ, P2627764212287270210.a k =
      ((2 * (k + (k + 1) / 3) : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 4
    · interval_cases k
      · unfold P2627764212287270210.a
        rw [SequenceMachineLib.rec_of_lt _ _
          (show (0 : ℕ) < ([0, 2, 6, 8] : List ℤ).length by decide)] <;> decide
      · unfold P2627764212287270210.a
        rw [SequenceMachineLib.rec_of_lt _ _
          (show (1 : ℕ) < ([0, 2, 6, 8] : List ℤ).length by decide)] <;> decide
      · unfold P2627764212287270210.a
        rw [SequenceMachineLib.rec_of_lt _ _
          (show (2 : ℕ) < ([0, 2, 6, 8] : List ℤ).length by decide)] <;> decide
      · unfold P2627764212287270210.a
        rw [SequenceMachineLib.rec_of_lt _ _
          (show (3 : ℕ) < ([0, 2, 6, 8] : List ℤ).length by decide)] <;> decide
    · have hstep : P2627764212287270210.a k =
          P2627764212287270210.a (k - 1) + P2627764212287270210.a (k - 3) -
            P2627764212287270210.a (k - 4) := by
        have hrec := SequenceMachineLib.rec_of_le ([0, 2, 6, 8] : List ℤ)
          (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := k)
          (by simp; omega)
        simpa [P2627764212287270210.a, show k - 1 < k by omega,
          show k - 3 < k by omega, show k - 4 < k by omega] using hrec
      rw [hstep, IH (k - 1) (by omega), IH (k - 3) (by omega), IH (k - 4) (by omega)]
      have hnat : 2 * ((k - 1) + ((k - 1) + 1) / 3) +
            2 * ((k - 3) + ((k - 3) + 1) / 3) =
          2 * (k + (k + 1) / 3) + 2 * ((k - 4) + ((k - 4) + 1) / 3) := by omega
      have hcast : ((2 * ((k - 1) + ((k - 1) + 1) / 3) +
              2 * ((k - 3) + ((k - 3) + 1) / 3) : ℕ) : ℤ) =
          ((2 * (k + (k + 1) / 3) + 2 * ((k - 4) + ((k - 4) + 1) / 3) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
  rw [ha_eq n, hnth]
  show ((2 * (n + (n + 1) / 3) : ℕ) : ℤ) = P2627764212287270210.a n
  exact (hb n).symm
