import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5-a(n-1)]` with `a(0)=2, a(1)=2` -/
theorem A047211.P12613584050984931100.correct : A047211.P12613584050984931100.Spec := by
  intro n
  have hf0 : P12613584050984931100.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 2] : List ℤ)
      (fun n f1 => 5 - f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P12613584050984931100.f1] using h
  have hf1 : P12613584050984931100.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 2] : List ℤ)
      (fun n f1 => 5 - f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P12613584050984931100.f1] using h
  have hf_step : ∀ k, P12613584050984931100.f1 (k + 2) =
      5 - P12613584050984931100.f1 (k + 1) := by
    intro k
    have h := SequenceMachineLib.rec_of_le ([2, 2] : List ℤ)
      (fun n f1 => 5 - f1 (n - 1)) (n := k + 2) (by simp)
    simpa [P12613584050984931100.f1] using h
  have hf_pair : ∀ k, P12613584050984931100.f1 (2 * k + 1) = 2 ∧
      P12613584050984931100.f1 (2 * k + 2) = 3 := by
    intro k
    induction k with
    | zero =>
      have hf2 : P12613584050984931100.f1 2 = 3 := by
        simpa [hf1] using hf_step 0
      exact ⟨by simpa using hf1, by simpa using hf2⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hodd : P12613584050984931100.f1 (2 * (k + 1) + 1) = 2 := by
        have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        have hidx2 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
        simp [hidx, hf_step (2 * k + 1), hidx2, ih2]
      have heven : P12613584050984931100.f1 (2 * (k + 1) + 2) = 3 := by
        have hidx : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by ring
        have hidx2 : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by ring
        simp [hidx, hf_step (2 * k + 2), hidx2, hodd]
      exact ⟨hodd, heven⟩
  have hs_even : ∀ k, (∑ j ∈ Finset.range (2 * k + 1),
      P12613584050984931100.f1 j) = 5 * (k : ℤ) + 2 := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ, hf0]
    | succ k ih =>
      have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      have hidx2 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
      rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ, ih, hidx2,
        (hf_pair k).1, (hf_pair k).2]
      push_cast
      ring
  have hs_odd : ∀ k, (∑ j ∈ Finset.range (2 * k + 2),
      P12613584050984931100.f1 j) = 5 * (k : ℤ) + 4 := by
    intro k
    have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by ring
    rw [hidx, Finset.sum_range_succ, hs_even k, (hf_pair k).1]
    push_cast
    ring
  have hn : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
    refine ⟨n / 2, ?_⟩
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    omega
  obtain ⟨k, rfl | rfl⟩ := hn
  · simp only [P12613584050984931100.a, A047211,
      A047211.P10684365419196022645.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hs_even k]
    apply Eq.symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · simp only [P12613584050984931100.a, A047211,
      A047211.P10684365419196022645.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [hidx, hs_odd k]
    apply Eq.symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
