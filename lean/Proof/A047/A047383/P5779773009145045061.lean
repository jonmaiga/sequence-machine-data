import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-and(1, n-1)]-2` -/
theorem A047383.P5779773009145045061.correct : A047383.P5779773009145045061.Spec := by
  intro n
  have hnatland : ∀ k : ℕ, Nat.land 1 k = k % 2 := by
    intro k
    first
      | omega
      | (simp; done)
      | (apply Nat.eq_of_testBit_eq; intro i; have hc : k % 2 = 0 ∨ k % 2 = 1 := (by omega); rcases hc with h | h <;> rw [h] <;> cases i <;> simp_all [Nat.testBit_land])
  have hland_nat : ∀ m : ℕ, Int.land 1 (m : ℤ) = ((m % 2 : ℕ) : ℤ) := by
    intro m
    change Int.land (Int.ofNat 1) (Int.ofNat m) = ((m % 2 : ℕ) : ℤ)
    simp only [Int.land]
    first
      | exact congrArg (fun x : ℕ => (x : ℤ)) (hnatland m)
      | (change ((Nat.land 1 m : ℕ) : ℤ) = ((m % 2 : ℕ) : ℤ); rw [hnatland m])
      | (norm_cast; exact hnatland m)
  have hland_neg : ∀ x : ℤ, Int.land x (-1) = x := by
    intro x
    change Int.land x (Int.negSucc 0) = x
    cases x with
    | ofNat m =>
      simp only [Int.land]
      simp
      first
        | exact Nat.ldiff_zero_right
        | exact Nat.ldiff_zero
        | omega
        | (apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_ldiff])
        | (apply Nat.eq_of_testBit_eq; intro i; simp)
        | simp [Nat.ldiff]
    | negSucc m =>
      simp only [Int.land]
      simp
  have hf_even : ∀ k : ℕ, P5779773009145045061.f1 (2 * k) = 3 := by
    intro k
    cases k with
    | zero =>
      show P5779773009145045061.f1 0 = 3
      have hcast : (((0 : ℕ) : ℤ) - 1) = -1 := by norm_num
      simp only [P5779773009145045061.f1, SequenceMachineLib.memo_apply]
      rw [hcast, hland_neg 1]
      norm_num
    | succ k =>
      have hcast : (((2 * (k + 1) : ℕ) : ℤ) - 1) = ((2 * k + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      simp only [P5779773009145045061.f1, SequenceMachineLib.memo_apply]
      rw [hcast, hland_nat]
      norm_num [show (2 * k + 1) % 2 = 1 by omega]
  have hf_odd : ∀ k : ℕ, P5779773009145045061.f1 (2 * k + 1) = 4 := by
    intro k
    have hcast : (((2 * k + 1 : ℕ) : ℤ) - 1) = ((2 * k : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [P5779773009145045061.f1, SequenceMachineLib.memo_apply]
    rw [hcast, hland_nat]
    norm_num [show (2 * k) % 2 = 0 by omega]
  have ha : ∀ m : ℕ, P5779773009145045061.a m =
      ∑ j ∈ Finset.range (m + 1), P5779773009145045061.f1 j - 2 := by
    intro m
    simp only [P5779773009145045061.a, SequenceMachineLib.memo_apply]
  have hastep : ∀ m : ℕ, P5779773009145045061.a (m + 1) =
      P5779773009145045061.a m + P5779773009145045061.f1 (m + 1) := by
    intro m
    rw [ha (m + 1), ha m, Finset.sum_range_succ]
    ring
  have hpair : ∀ k : ℕ, P5779773009145045061.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      P5779773009145045061.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      have h0f : P5779773009145045061.f1 0 = 3 := by
        have h := hf_even 0
        simpa using h
      have h1f : P5779773009145045061.f1 1 = 4 := by
        have h := hf_odd 0
        simpa using h
      have ha0 : P5779773009145045061.a 0 = 1 := by
        rw [ha 0]
        simp [h0f]
      have ha1 : P5779773009145045061.a 1 = 5 := by
        have hs := hastep 0
        simpa [ha0, h1f] using hs
      constructor <;> simp [ha0, ha1]
    | succ k ih =>
      have heven : P5779773009145045061.a (2 * (k + 1)) = 7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hastep (2 * k + 1), ih.2]
        have e2 : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
        rw [e2, hf_even (k + 1)]
        push_cast
        ring
      have hodd : P5779773009145045061.a (2 * (k + 1) + 1) = 7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        rw [hastep (2 * (k + 1)), heven, hf_odd (k + 1)]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have hnk : n = 2 * k := by omega
    rw [hnk, (hpair k).1]
    have hrhs : A047383 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
      simp only [A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply]
      have eNat : 2 * k + 1 - 1 = 2 * k := by omega
      rw [eNat, Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    exact hrhs.symm
  · obtain ⟨k, hk⟩ := hn
    have hnk : n = 2 * k + 1 := hk
    rw [hnk, (hpair k).2]
    have hrhs : A047383 (2 * k + 1 + 1) = 7 * (k : ℤ) + 5 := by
      simp only [A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply]
      have eNat : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
      rw [eNat, Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    exact hrhs.symm
