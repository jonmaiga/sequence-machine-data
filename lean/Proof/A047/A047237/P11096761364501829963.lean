import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-8+(1-(-1)^(n+1))*(-1)^((n+1)*n/2))/4` -/
theorem A047237.P11096761364501829963.correct : A047237.P11096761364501829963.Spec := by
  have hb4 : ∀ m : ℕ, A047237.P11499323888522605392.a (m + 4) = A047237.P11499323888522605392.a m + 6 := by
    intro m
    unfold A047237.P11499323888522605392.a
    rw [SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 2, 4] (fun n a => a (n - 4) + 6) (n := m + 4) (Nat.le_add_left 4 m)]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show m < m + 4 by omega)]
  have hb0 : A047237.P11499323888522605392.a 0 = 0 := by
    unfold A047237.P11499323888522605392.a
    exact SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n a => a (n - 4) + 6) (n := 0) (by decide)
  have hb1 : A047237.P11499323888522605392.a 1 = 1 := by
    unfold A047237.P11499323888522605392.a
    exact SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n a => a (n - 4) + 6) (n := 1) (by decide)
  have hb2 : A047237.P11499323888522605392.a 2 = 2 := by
    unfold A047237.P11499323888522605392.a
    exact SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n a => a (n - 4) + 6) (n := 2) (by decide)
  have hb3 : A047237.P11499323888522605392.a 3 = 4 := by
    unfold A047237.P11499323888522605392.a
    exact SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n a => a (n - 4) + 6) (n := 3) (by decide)
  have hbgen : ∀ k m : ℕ, A047237.P11499323888522605392.a (4 * k + m) = A047237.P11499323888522605392.a m + 6 * k := by
    intro k
    induction k with
    | zero =>
      intro m
      simp
    | succ k ih =>
      intro m
      have heq : 4 * (k + 1) + m = (4 * k + m) + 4 := by ring
      rw [heq, hb4, ih m]
      ring
  have hA : ∀ m : ℕ, (A047237 (m + 1) : ℝ) = (A047237.P11499323888522605392.a m : ℝ) := by
    intro m
    simp [A047237]
  intro n
  simp only [A047237.P11096761364501829963.a, SequenceMachineLib.memo_apply]
  rw [hA]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), by omega⟩
  rw [hbgen]
  have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrcases with rfl | rfl | rfl | rfl
  · have hexp : (((((4 * k + 0 : ℕ) : ℚ) + 1) * ((4 * k + 0 : ℕ) : ℚ) : ℚ) : ℝ) / 2 = ((2 * k * (4 * k + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    have h1 : (-1 : ℝ) ^ (4 * k + 0 + 1) = -1 := by
      have he : 4 * k + 0 + 1 = 2 * (2 * k) + 1 := by ring
      rw [he]
      simp [pow_mul, pow_succ]
    have h2 : (-1 : ℝ) ^ (2 * k * (4 * k + 1)) = 1 := by
      have he : 2 * k * (4 * k + 1) = 2 * (k * (4 * k + 1)) := by ring
      rw [he]
      simp [pow_mul]
    rw [hexp, Real.rpow_natCast, h1, h2, hb0]
    push_cast
    ring
  · have h1 : (-1 : ℝ) ^ (4 * k + 1 + 1) = 1 := by
      have he : 4 * k + 1 + 1 = 2 * (2 * k + 1) := by ring
      rw [he]
      simp [pow_mul]
    rw [h1, hb1]
    simp only [sub_self, zero_mul, add_zero]
    push_cast
    ring
  · have hexp : (((((4 * k + 2 : ℕ) : ℚ) + 1) * ((4 * k + 2 : ℕ) : ℚ) : ℚ) : ℝ) / 2 = (((2 * k + 1) * (4 * k + 3) : ℕ) : ℝ) := by
      push_cast
      ring
    have h1 : (-1 : ℝ) ^ (4 * k + 2 + 1) = -1 := by
      have he : 4 * k + 2 + 1 = 2 * (2 * k + 1) + 1 := by ring
      rw [he]
      simp [pow_mul, pow_succ]
    have h2 : (-1 : ℝ) ^ ((2 * k + 1) * (4 * k + 3)) = -1 := by
      have he : (2 * k + 1) * (4 * k + 3) = 2 * (4 * k * k + 5 * k + 1) + 1 := by ring
      rw [he]
      simp [pow_mul, pow_succ]
    rw [hexp, Real.rpow_natCast, h1, h2, hb2]
    push_cast
    ring
  · have h1 : (-1 : ℝ) ^ (4 * k + 3 + 1) = 1 := by
      have he : 4 * k + 3 + 1 = 2 * (2 * k + 2) := by ring
      rw [he]
      simp [pow_mul]
    rw [h1, hb3]
    simp only [sub_self, zero_mul, add_zero]
    push_cast
    ring
