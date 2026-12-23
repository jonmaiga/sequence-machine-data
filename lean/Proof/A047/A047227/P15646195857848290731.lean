import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[xor(1, 1+3*n)]` -/
theorem A047227.P15646195857848290731.correct : A047227.P15646195857848290731.Spec := by
  classical
  intro n
  have hf : ∀ j, P15646195857848290731.f1 j = Nat.xor 1 (1 + 3 * j) := by
    intro j
    simp [P15646195857848290731.f1]
  have hxor1 : ∀ m : ℕ, Nat.xor 1 m = if m % 2 = 0 then m + 1 else m - 1 := by
    intro m
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      have he : Nat.xor 1 m = (1 : ℕ) ^^^ m := rfl
      rw [he]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp [Nat.testBit_xor, Nat.odd_iff, hm, show (m + 1) % 2 = 1 by omega] <;> omega
      | succ i =>
        have h1 : Nat.testBit 1 (i + 1) = false := by simp [Nat.testBit_succ]
        have hm2 : (m + 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_xor, h1]
        simp [Nat.testBit_succ, hm2]
    · rw [if_neg hm]
      have he : Nat.xor 1 m = (1 : ℕ) ^^^ m := rfl
      rw [he]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp [Nat.testBit_xor, Nat.odd_iff, show m % 2 = 1 by omega, show (m - 1) % 2 = 0 by omega] <;> omega
      | succ i =>
        have h1 : Nat.testBit 1 (i + 1) = false := by simp [Nat.testBit_succ]
        have hm2 : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_xor, h1]
        simp [Nat.testBit_succ, hm2]
  have hiff : ∀ x : ℕ, (∀ j, P15646195857848290731.f1 j ≠ x) ↔
      (x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4) := by
    intro x
    constructor
    · intro hx
      have h6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases h6 with h | h | h | h | h | h
      · exfalso
        apply hx (x / 3)
        rw [hf (x / 3), hxor1 (1 + 3 * (x / 3)), if_neg (by omega)]
        omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso
        apply hx ((x - 2) / 3)
        rw [hf ((x - 2) / 3), hxor1 (1 + 3 * ((x - 2) / 3)), if_pos (by omega)]
        omega
    · intro hx j hj
      rw [hf j, hxor1 (1 + 3 * j)] at hj
      by_cases hp : (1 + 3 * j) % 2 = 0
      · rw [if_pos hp] at hj
        rcases hx with h | h | h | h <;> omega
      · rw [if_neg hp] at hj
        rcases hx with h | h | h | h <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P15646195857848290731.f1 j ≠ x) m =
      4 * (m / 6) + (m % 6 - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have h6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases h6 with h | h | h | h | h | h
      · have hp : ¬ (∀ j, P15646195857848290731.f1 j ≠ m) := by
          rw [hiff m]
          omega
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P15646195857848290731.f1 j ≠ m := (hiff m).mpr (Or.inl h)
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P15646195857848290731.f1 j ≠ m := (hiff m).mpr (Or.inr (Or.inl h))
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P15646195857848290731.f1 j ≠ m := (hiff m).mpr (Or.inr (Or.inr (Or.inl h)))
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P15646195857848290731.f1 j ≠ m := (hiff m).mpr (Or.inr (Or.inr (Or.inr h)))
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ j, P15646195857848290731.f1 j ≠ m) := by
          rw [hiff m]
          omega
        rw [if_neg hp]
        omega
  have hp_g : ∀ j, P15646195857848290731.f1 j ≠ (6 * (n / 4) + (n % 4) + 1) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P15646195857848290731.f1 j ≠ x)
      (6 * (n / 4) + (n % 4) + 1) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P15646195857848290731.f1 j ≠ x) n =
      6 * (n / 4) + (n % 4) + 1 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P15646195857848290731.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P15646195857848290731.a n = 6 * (n / 4) + (n % 4) + 1 := by
    simp only [P15646195857848290731.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hb : ∀ k : ℕ, P11666463329436393676.a k =
      ((6 * (k / 4) + (k % 4) + 1 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> norm_num [P11666463329436393676.a, SequenceMachineLib.rec_of_lt]
      · have hk5 : 5 ≤ k := by omega
        have hstep : P11666463329436393676.a k =
            P11666463329436393676.a (k - 1) + P11666463329436393676.a (k - 4) -
              P11666463329436393676.a (k - 5) := by
          have h := SequenceMachineLib.rec_of_le ([(1 : ℤ), 2, 3, 4, 7] : List ℤ)
            (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
            (show ([(1 : ℤ), 2, 3, 4, 7] : List ℤ).length ≤ k by simp; omega)
          simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega] at h
          exact h
        rw [hstep, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
        omega
  have hA : A047227 (n + 1) = P11666463329436393676.a n := by
    simp only [A047227, Nat.add_sub_cancel]
  rw [ha, hA, hb n]
