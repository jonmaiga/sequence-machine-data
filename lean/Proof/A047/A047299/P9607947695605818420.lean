import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[A011858(n)]+n` -/
theorem A047299.P9607947695605818420.correct : A047299.P9607947695605818420.Spec := by
  intro n
  simp only [A047299.P9607947695605818420.a, A047299.P9607947695605818420.f1, SequenceMachineLib.memo_apply]
  obtain ⟨q, r, hr, hn⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r := by
    refine ⟨n / 5, n % 5, ?_, ?_⟩ <;> omega
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl | rfl
  · have h1 : A011858 n = 5 * (q : ℤ) ^ 2 - (q : ℤ) := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have hn1 : n + 1 = 5 * q + 1 := by omega
    have h2 : A011858 (n + 1) = 5 * (q : ℤ) ^ 2 + (q : ℤ) := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn1, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have h3 : A047299 (n + 1) = 7 * (q : ℤ) := by
      simp only [A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    rw [h1, h2, h3, hn]
    push_cast
    ring
  · have h1 : A011858 n = 5 * (q : ℤ) ^ 2 + (q : ℤ) := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have hn1 : n + 1 = 5 * q + 2 := by omega
    have h2 : A011858 (n + 1) = 5 * (q : ℤ) ^ 2 + 3 * (q : ℤ) := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn1, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have h3 : A047299 (n + 1) = 7 * (q : ℤ) + 1 := by
      simp only [A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    rw [h1, h2, h3, hn]
    push_cast
    ring
  · have h1 : A011858 n = 5 * (q : ℤ) ^ 2 + 3 * (q : ℤ) := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have hn1 : n + 1 = 5 * q + 3 := by omega
    have h2 : A011858 (n + 1) = 5 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 1 := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn1, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have h3 : A047299 (n + 1) = 7 * (q : ℤ) + 3 := by
      simp only [A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    rw [h1, h2, h3, hn]
    push_cast
    ring
  · have h1 : A011858 n = 5 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 1 := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have hn1 : n + 1 = 5 * q + 4 := by omega
    have h2 : A011858 (n + 1) = 5 * (q : ℤ) ^ 2 + 7 * (q : ℤ) + 2 := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn1, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have h3 : A047299 (n + 1) = 7 * (q : ℤ) + 4 := by
      simp only [A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    rw [h1, h2, h3, hn]
    push_cast
    ring
  · have h1 : A011858 n = 5 * (q : ℤ) ^ 2 + 7 * (q : ℤ) + 2 := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have hn1 : n + 1 = 5 * q + 5 := by omega
    have h2 : A011858 (n + 1) = 5 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 4 := by
      simp only [A011858, A011858.P16234308487928340219.a, SequenceMachineLib.memo_apply]
      rw [hn1, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    have h3 : A047299 (n + 1) = 7 * (q : ℤ) + 6 := by
      simp only [A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      rw [hn, Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    rw [h1, h2, h3, hn]
    push_cast
    ring
