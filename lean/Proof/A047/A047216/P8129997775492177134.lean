import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)²]-3` -/
theorem A047216.P8129997775492177134.correct : A047216.P8129997775492177134.Spec := by
  intro n
  have hf_even : ∀ k : ℕ, P8129997775492177134.f1 (2 * k) = 4 := by
    intro k
    have hg : Nat.gcd 2 (2 * k) = 2 := by
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left 2 _
      · exact Nat.dvd_gcd dvd_rfl ⟨k, by ring⟩
    simp only [P8129997775492177134.f1, SequenceMachineLib.memo_apply]
    rw [hg]
    norm_num
  have hf_odd : ∀ k : ℕ, P8129997775492177134.f1 (2 * k + 1) = 1 := by
    intro k
    have hg : Nat.gcd 2 (2 * k + 1) = 1 := by
      have h1 : Nat.gcd 2 (2 * k + 1) ∣ 2 := Nat.gcd_dvd_left 2 _
      have h2 : Nat.gcd 2 (2 * k + 1) ∣ 2 * k + 1 := Nat.gcd_dvd_right 2 _
      have hle : Nat.gcd 2 (2 * k + 1) ≤ 2 := Nat.le_of_dvd (by norm_num) h1
      rcases (show Nat.gcd 2 (2 * k + 1) = 0 ∨ Nat.gcd 2 (2 * k + 1) = 1 ∨
          Nat.gcd 2 (2 * k + 1) = 2 by omega) with h | h | h
      · rw [h] at h1
        simp at h1
      · exact h
      · rw [h] at h2
        obtain ⟨c, hc⟩ := h2
        exfalso
        omega
    simp only [P8129997775492177134.f1, SequenceMachineLib.memo_apply]
    rw [hg]
    norm_num
  have hb0 : A047216.P8081485729369326129.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ)]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) (n := 0) Nat.zero_lt_one
    simpa [A047216.P8081485729369326129.a] using h
  have hb_step : ∀ m : ℕ, A047216.P8081485729369326129.a (m + 1) =
      5 * (m : ℤ) + 3 - A047216.P8081485729369326129.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ)]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) (n := m + 1)
      (Nat.succ_le_succ (Nat.zero_le m))
    simp only [A047216.P8081485729369326129.a]
    rw [h]
    simp <;> push_cast <;> ring
  have hL_step : ∀ n : ℕ, P8129997775492177134.a (n + 1) =
      P8129997775492177134.a n + (P8129997775492177134.f1 (n + 1) : ℤ) := by
    intro n
    simp only [P8129997775492177134.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hL0 : P8129997775492177134.a 0 = 1 := by
    have h0 : P8129997775492177134.f1 0 = 4 := by
      have h := hf_even 0
      simpa using h
    simp only [P8129997775492177134.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h0]
    norm_num
  have hpair : ∀ k : ℕ, P8129997775492177134.a (2 * k) = 5 * (k : ℤ) + 1 ∧
      P8129997775492177134.a (2 * k + 1) = 5 * (k : ℤ) + 2 ∧
      A047216.P8081485729369326129.a (2 * k) = 5 * (k : ℤ) + 1 ∧
      A047216.P8081485729369326129.a (2 * k + 1) = 5 * (k : ℤ) + 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [hL0, hb0, hf_odd 0, hb_step 0, hL_step 0]
    | succ k ih =>
      obtain ⟨ihL0, ihL1, ihB0, ihB1⟩ := ih
      have stepL_even : P8129997775492177134.a (2 * (k + 1)) =
          5 * ((k + 1 : ℕ) : ℤ) + 1 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hL_step (2 * k + 1), ihL1,
          show (2 * k + 1) + 1 = 2 * (k + 1) by ring, hf_even (k + 1)]
        push_cast
        ring
      have stepL_odd : P8129997775492177134.a (2 * (k + 1) + 1) =
          5 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [hL_step (2 * (k + 1)), stepL_even, hf_odd (k + 1)]
        push_cast
        ring
      have stepB_even : A047216.P8081485729369326129.a (2 * (k + 1)) =
          5 * ((k + 1 : ℕ) : ℤ) + 1 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hb_step (2 * k + 1), ihB1]
        push_cast
        ring
      have stepB_odd : A047216.P8081485729369326129.a (2 * (k + 1) + 1) =
          5 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [hb_step (2 * (k + 1)), stepB_even]
        push_cast
        ring
      exact ⟨stepL_even, stepL_odd, stepB_even, stepB_odd⟩
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have hk2 : n = 2 * k := by omega
    have h := hpair k
    rw [hk2]
    simp only [A047216, Nat.add_sub_cancel]
    rw [h.1, h.2.2.1]
  · obtain ⟨k, hk⟩ := hn
    have h := hpair k
    rw [hk]
    simp only [A047216, Nat.add_sub_cancel]
    rw [h.2.1, h.2.2.2]
