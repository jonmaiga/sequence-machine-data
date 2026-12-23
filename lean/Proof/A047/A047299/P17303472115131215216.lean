import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(7*lcm(n, n)/5)` -/
theorem A047299.P17303472115131215216.correct : A047299.P17303472115131215216.Spec := by
  intro n
  have hlcm : Nat.lcm n n = n := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_refl n) (dvd_refl n)
    · exact Nat.dvd_lcm_left n n
  have hLHS : P17303472115131215216.a n = ⌊7 * (n : ℚ) / 5 + 1 / 2⌋ := by
    simp only [P17303472115131215216.a, SequenceMachineLib.memo_apply, hlcm]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity : (0 : ℚ) ≤ 7 * ((n : ℚ) / 5))]
    congr 1
    ring
  have hRHS : A047299 (n + 1) = ⌊(7 * (n : ℚ) + 2) / 5⌋ := by
    simp only [A047299, A047299.P833141866872838248.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    congr 1
    push_cast
    ring
  rw [hLHS, hRHS]
  obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := by
    refine ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hnQ : (n : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn
  interval_cases r
  · have h1 : ⌊7 * (n : ℚ) / 5 + 1 / 2⌋ = 7 * (q : ℤ) := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    have h2 : ⌊(7 * (n : ℚ) + 2) / 5⌋ = 7 * (q : ℤ) := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    rw [h1, h2]
  · have h1 : ⌊7 * (n : ℚ) / 5 + 1 / 2⌋ = 7 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    have h2 : ⌊(7 * (n : ℚ) + 2) / 5⌋ = 7 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    rw [h1, h2]
  · have h1 : ⌊7 * (n : ℚ) / 5 + 1 / 2⌋ = 7 * (q : ℤ) + 3 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    have h2 : ⌊(7 * (n : ℚ) + 2) / 5⌋ = 7 * (q : ℤ) + 3 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    rw [h1, h2]
  · have h1 : ⌊7 * (n : ℚ) / 5 + 1 / 2⌋ = 7 * (q : ℤ) + 4 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    have h2 : ⌊(7 * (n : ℚ) + 2) / 5⌋ = 7 * (q : ℤ) + 4 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    rw [h1, h2]
  · have h1 : ⌊7 * (n : ℚ) / 5 + 1 / 2⌋ = 7 * (q : ℤ) + 6 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    have h2 : ⌊(7 * (n : ℚ) + 2) / 5⌋ = 7 * (q : ℤ) + 6 := by
      rw [Int.floor_eq_iff, hnQ]
      push_cast
      constructor <;> linarith
    rw [h1, h2]
