import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=3` -/
theorem A047369.P17573069421950337574.correct : A047369.P17573069421950337574.Spec := by
  intro n
  have hf_0 : P17573069421950337574.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P17573069421950337574.f1] using h
  have hf_1 : P17573069421950337574.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P17573069421950337574.f1] using h
  have hf_2 : P17573069421950337574.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P17573069421950337574.f1] using h
  have hf_3 : P17573069421950337574.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P17573069421950337574.f1] using h
  have hf_4 : P17573069421950337574.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P17573069421950337574.f1] using h
  have hf_5 : P17573069421950337574.f1 5 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P17573069421950337574.f1] using h
  have hf_formula : ∀ k, P17573069421950337574.f1 k =
      if 5 ∣ k ∧ 5 ≤ k then 3 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> simp [hf_0, hf_1, hf_2, hf_3, hf_4, hf_5]
      · have hle6 : 6 ≤ k := by omega
        have hstep : P17573069421950337574.f1 k =
            P17573069421950337574.f1 (k - 5) ^ P17573069421950337574.f1 (k - 1) := by
          have h := SequenceMachineLib.rec_of_le ([1, 1, 1, 1, 1, 3] : List ℕ)
            (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := k) (by show 6 ≤ k; omega)
          have h5lt : k - 5 < k := by omega
          have h1lt : k - 1 < k := by omega
          simpa [P17573069421950337574.f1, h5lt, h1lt] using h
        rw [hstep, ih (k - 5) (by omega), ih (k - 1) (by omega)]
        by_cases hk5 : 5 ∣ k ∧ 5 ≤ k
        · have hA : 5 ∣ k - 5 ∧ 5 ≤ k - 5 := by omega
          have hB : ¬ (5 ∣ k - 1 ∧ 5 ≤ k - 1) := by omega
          rw [if_pos hA, if_neg hB, if_pos hk5]
          norm_num
        · have hA : ¬ (5 ∣ k - 5 ∧ 5 ≤ k - 5) := by omega
          rw [if_neg hA, if_neg hk5]
          simp
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 5⌋ = ((m / 5 : ℕ) : ℤ) := by
    intro m
    have hmod : m % 5 < 5 := Nat.mod_lt m (by norm_num)
    have hdm : (m : ℚ) = 5 * ((m / 5 : ℕ) : ℚ) + ((m % 5 : ℕ) : ℚ) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.div_add_mod m 5).symm
      push_cast at h
      linarith
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have hmodQ : ((m % 5 : ℕ) : ℚ) < 5 := by exact_mod_cast hmod
    have hmodQ0 : (0 : ℚ) ≤ ((m % 5 : ℕ) : ℚ) := by positivity
    have hdiv : (m : ℚ) / 5 = ((m / 5 : ℕ) : ℚ) + ((m % 5 : ℕ) : ℚ) / 5 := by
      rw [hdm]
      ring
    rw [hdiv]
    constructor <;> linarith
  have hsum : ∀ k, ∑ j ∈ Finset.range (k + 1), P17573069421950337574.f1 j =
      (k + 1) + 2 * (k / 5) := by
    intro k
    induction k with
    | zero => simp [hf_0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf_formula (k + 1)]
      by_cases h : 5 ∣ (k + 1) ∧ 5 ≤ k + 1
      · rw [if_pos h]
        omega
      · rw [if_neg h]
        omega
  simp only [P17573069421950337574.a, A047369, A047369.P276909241574497612.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hsum n, hfloor n]
  push_cast
  ring
