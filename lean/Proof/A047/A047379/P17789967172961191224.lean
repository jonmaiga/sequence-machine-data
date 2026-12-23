import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1, a(4)=2` -/
theorem A047379.P17789967172961191224.correct : A047379.P17789967172961191224.Spec := by
  intro n
  have hs0 : P17789967172961191224.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2]
      (fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    simpa [P17789967172961191224.f1] using h
  have hs1 : P17789967172961191224.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2]
      (fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    simpa [P17789967172961191224.f1] using h
  have hs2 : P17789967172961191224.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2]
      (fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    simpa [P17789967172961191224.f1] using h
  have hs3 : P17789967172961191224.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2]
      (fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    simpa [P17789967172961191224.f1] using h
  have hs4 : P17789967172961191224.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2]
      (fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    simpa [P17789967172961191224.f1] using h
  have hf : ∀ k : ℕ, P17789967172961191224.f1 k =
      if k = 0 then 0 else if k % 4 = 3 then 1 else 2 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · interval_cases k <;> simp [hs0, hs1, hs2, hs3, hs4]
    · have hlen : ([0, 2, 2, 1, 2] : List ℕ).length ≤ k := by
        show 5 ≤ k
        omega
      have hrec : P17789967172961191224.f1 k =
          P17789967172961191224.f1 (k - 4) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 2, 1, 2]
          (fun n f1 => f1 (n - 4)) (n := k) hlen
        have hlt : k - 4 < k := by omega
        simpa [P17789967172961191224.f1, hlt] using h
      rw [hrec, ih (k - 4) (by omega)]
      split_ifs <;> omega
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1),
      P17789967172961191224.f1 j = (7 * m + 2) / 4 := by
    intro m
    induction m with
    | zero => simp [hs0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      have hne : k + 1 ≠ 0 := by omega
      have hmod : (k + 1) % 4 = 0 ∨ (k + 1) % 4 = 1 ∨
          (k + 1) % 4 = 2 ∨ (k + 1) % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · rw [if_neg hne, if_neg (show ¬ (k + 1) % 4 = 3 by omega)]
        omega
      · rw [if_neg hne, if_neg (show ¬ (k + 1) % 4 = 3 by omega)]
        omega
      · rw [if_neg hne, if_neg (show ¬ (k + 1) % 4 = 3 by omega)]
        omega
      · rw [if_neg hne, if_pos hm]
        omega
  have ha : P17789967172961191224.a n =
      ∑ j ∈ Finset.range (n + 1), P17789967172961191224.f1 j := by
    simp only [P17789967172961191224.a, SequenceMachineLib.memo_apply]
  rw [ha, hsum n]
  simp only [A047379, A047379.P17549480005259058231.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  generalize hm : (7 * n + 2) / 4 = m
  have hq1 : (4 : ℚ) * (m : ℚ) ≤ 7 * (n : ℚ) + 2 := by
    exact_mod_cast (show 4 * m ≤ 7 * n + 2 by omega)
  have hq2 : 7 * (n : ℚ) + 2 < 4 * ((m : ℚ) + 1) := by
    exact_mod_cast (show 7 * n + 2 < 4 * (m + 1) by omega)
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith
