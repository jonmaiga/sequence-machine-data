import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*round(n/3)+n` -/
theorem A047266.P2900072827225178375.correct : A047266.P2900072827225178375.Spec := by
  intro n
  have hf : ∀ m : ℕ, P2900072827225178375.a m =
      3 * SequenceMachineLib.roundAway ((m : ℚ) / 3) + (m : ℤ) := by
    intro m
    simp [P2900072827225178375.a]
  have hr0 : ∀ k : ℕ, SequenceMachineLib.roundAway (((3 * k : ℕ) : ℚ) / 3) = (k : ℤ) := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    constructor <;> linarith
  have hr1 : ∀ k : ℕ, SequenceMachineLib.roundAway (((3 * k + 1 : ℕ) : ℚ) / 3) = (k : ℤ) := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    constructor <;> linarith
  have hr2 : ∀ k : ℕ, SequenceMachineLib.roundAway (((3 * k + 2 : ℕ) : ℚ) / 3) = (k : ℤ) + 1 := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    constructor <;> linarith
  have hf0 : P2900072827225178375.a 0 = 0 := by
    norm_num [hf, SequenceMachineLib.roundAway]
  have hf1 : P2900072827225178375.a 1 = 1 := by
    norm_num [hf, SequenceMachineLib.roundAway]
  have hf2 : P2900072827225178375.a 2 = 5 := by
    norm_num [hf, SequenceMachineLib.roundAway]
  have hf3 : P2900072827225178375.a 3 = 6 := by
    norm_num [hf, SequenceMachineLib.roundAway]
  have hf_rec : ∀ n : ℕ, 4 ≤ n →
      P2900072827225178375.a (n - 1) + P2900072827225178375.a (n - 3) -
        P2900072827225178375.a (n - 4) = P2900072827225178375.a n := by
    intro n hn
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have h := Nat.mod_lt n (by norm_num : 0 < 3)
      omega
    rcases hmod with h | h | h
    · obtain ⟨K, rfl⟩ : ∃ K, n = 3 * K + 6 := ⟨n / 3 - 2, by omega⟩
      have e0 : 3 * K + 6 = 3 * (K + 2) := by ring
      have e1 : 3 * K + 6 - 1 = 3 * (K + 1) + 2 := by omega
      have e2 : 3 * K + 6 - 3 = 3 * (K + 1) := by omega
      have e3 : 3 * K + 6 - 4 = 3 * K + 2 := by omega
      rw [e1, e2, e3, e0]
      simp only [hf, hr0, hr1, hr2]
      push_cast
      ring
    · obtain ⟨K, rfl⟩ : ∃ K, n = 3 * K + 4 := ⟨n / 3 - 1, by omega⟩
      have e0 : 3 * K + 4 = 3 * (K + 1) + 1 := by ring
      have e1 : 3 * K + 4 - 1 = 3 * (K + 1) := by omega
      have e2 : 3 * K + 4 - 3 = 3 * K + 1 := by omega
      have e3 : 3 * K + 4 - 4 = 3 * K := by omega
      rw [e1, e2, e3, e0]
      simp only [hf, hr0, hr1, hr2]
      push_cast
      ring
    · obtain ⟨K, rfl⟩ : ∃ K, n = 3 * K + 5 := ⟨n / 3 - 1, by omega⟩
      have e0 : 3 * K + 5 = 3 * (K + 1) + 2 := by ring
      have e1 : 3 * K + 5 - 1 = 3 * (K + 1) + 1 := by omega
      have e2 : 3 * K + 5 - 3 = 3 * K + 2 := by omega
      have e3 : 3 * K + 5 - 4 = 3 * K + 1 := by omega
      rw [e1, e2, e3, e0]
      simp only [hf, hr0, hr1, hr2]
      push_cast
      ring
  have hb0 : P2940400626504877787.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simp only [P2940400626504877787.a]
    exact h
  have hb1 : P2940400626504877787.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simp only [P2940400626504877787.a]
    exact h
  have hb2 : P2940400626504877787.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simp only [P2940400626504877787.a]
    exact h
  have hb3 : P2940400626504877787.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simp only [P2940400626504877787.a]
    exact h
  have hb_rec : ∀ n : ℕ, 4 ≤ n → P2940400626504877787.a n =
      P2940400626504877787.a (n - 1) + P2940400626504877787.a (n - 3) -
        P2940400626504877787.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    dsimp only at h
    rw [if_pos h1, if_pos h2, if_pos h3] at h
    simp only [P2940400626504877787.a]
    exact h
  have key : ∀ n : ℕ, P2940400626504877787.a n = P2900072827225178375.a n := by
    intro N
    refine Nat.strong_induction_on N ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n
      · rw [hb0, hf0]
      · rw [hb1, hf1]
      · rw [hb2, hf2]
      · rw [hb3, hf3]
    · have hn4 : 4 ≤ n := by omega
      rw [hb_rec n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      exact hf_rec n hn4
  simpa [A047266] using (key n).symm
