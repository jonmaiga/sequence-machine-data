import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(∑[3/a(n-1)])` with `a(0)=0, a(1)=2` -/
theorem A047293.P8376101787511559498.correct : A047293.P8376101787511559498.Spec := by
  have hf0 : P8376101787511559498.f1 0 = 0 := by
    show SequenceMachineLib.rec [(0 : ℚ), 2] (fun n f1 => 3 / f1 (n - 1)) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hf1 : P8376101787511559498.f1 1 = 2 := by
    show SequenceMachineLib.rec [(0 : ℚ), 2] (fun n f1 => 3 / f1 (n - 1)) 1 = 2
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hf_step : ∀ n, 2 ≤ n → P8376101787511559498.f1 n = 3 / P8376101787511559498.f1 (n - 1) := by
    intro n hn
    show SequenceMachineLib.rec [(0 : ℚ), 2] (fun n f1 => 3 / f1 (n - 1)) n = 3 / SequenceMachineLib.rec [(0 : ℚ), 2] (fun n f1 => 3 / f1 (n - 1)) (n - 1)
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 1 < n by omega]
  have hf_pair : ∀ k, P8376101787511559498.f1 (2 * k + 1) = 2 ∧ P8376101787511559498.f1 (2 * k + 2) = 3 / 2 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hf1
      · have h : P8376101787511559498.f1 2 = 3 / P8376101787511559498.f1 (2 - 1) := hf_step 2 (by norm_num)
        rw [show (2 : ℕ) - 1 = 1 by norm_num, hf1] at h
        simpa using h
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hodd : P8376101787511559498.f1 (2 * (k + 1) + 1) = 2 := by
        rw [hf_step (2 * (k + 1) + 1) (by omega), show 2 * (k + 1) + 1 - 1 = 2 * k + 2 by omega, ih2]
        norm_num
      have heven : P8376101787511559498.f1 (2 * (k + 1) + 2) = 3 / 2 := by
        rw [hf_step (2 * (k + 1) + 2) (by omega), show 2 * (k + 1) + 2 - 1 = 2 * (k + 1) + 1 by omega, hodd]
      exact ⟨hodd, heven⟩
  have hsum : ∀ k, (∑ j ∈ Finset.range (2 * k + 1), P8376101787511559498.f1 j) = 7 * (k : ℚ) / 2 ∧ (∑ j ∈ Finset.range (2 * k + 2), P8376101787511559498.f1 j) = 7 * (k : ℚ) / 2 + 2 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [Finset.sum_range_succ, hf0]
      · simp [Finset.sum_range_succ, hf0, hf1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hfirst : (∑ j ∈ Finset.range (2 * (k + 1) + 1), P8376101787511559498.f1 j) = 7 * ((k + 1 : ℕ) : ℚ) / 2 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ, ih2, (hf_pair k).2]
        push_cast
        ring
      have hsecond : (∑ j ∈ Finset.range (2 * (k + 1) + 2), P8376101787511559498.f1 j) = 7 * ((k + 1 : ℕ) : ℚ) / 2 + 2 := by
        rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, Finset.sum_range_succ, hfirst, (hf_pair (k + 1)).1]
      exact ⟨hfirst, hsecond⟩
  intro n
  have hPa : P8376101787511559498.a n = SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), P8376101787511559498.f1 j) := rfl
  have hA : A047293 (n + 1) = ⌊(⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2⌋ := rfl
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    have hceil : ⌈(7 * ((2 * k : ℕ) : ℚ) + 2) / 2⌉ = 7 * (k : ℤ) + 1 := by
      apply Int.ceil_eq_iff.mpr
      constructor <;> push_cast <;> linarith
    rw [hPa, (hsum k).1, hA]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), hceil]
    congr 1
    push_cast
    ring
  · subst hk
    have hceil : ⌈(7 * ((2 * k + 1 : ℕ) : ℚ) + 2) / 2⌉ = 7 * (k : ℤ) + 5 := by
      apply Int.ceil_eq_iff.mpr
      constructor <;> push_cast <;> linarith
    rw [hPa, hA, show 2 * k + 1 + 1 = 2 * k + 2 by ring, (hsum k).2]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), hceil]
    congr 1
    push_cast
    ring
