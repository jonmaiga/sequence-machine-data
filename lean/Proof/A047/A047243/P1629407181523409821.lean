import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²]+xor(1, n)` -/
theorem A047243.P1629407181523409821.correct : A047243.P1629407181523409821.Spec := by
  intro n
  have hxor_odd_aux : ∀ k : ℕ, (1 : ℕ) ^^^ (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      have h1 : Nat.testBit 1 0 = true := by decide
      have h2 : Nat.testBit (2 * k + 1) 0 = true := by
        simp [Nat.testBit_zero] <;> omega
      have h3 : Nat.testBit (2 * k) 0 = false := by
        simp [Nat.testBit_zero] <;> omega
      rw [h1, h2, h3]
      decide
    | succ j =>
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      have h2 : Nat.testBit (2 * k + 1) (j + 1) = Nat.testBit k j := by
        rw [Nat.testBit_succ]
        have hd : (2 * k + 1) / 2 = k := by omega
        rw [hd]
      have h3 : Nat.testBit (2 * k) (j + 1) = Nat.testBit k j := by
        rw [Nat.testBit_succ]
        have hd : (2 * k) / 2 = k := by omega
        rw [hd]
      rw [h1, h2, h3]
      simp
  have hxor_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := hxor_odd_aux
  have hxor_even : ∀ m : ℕ, Nat.xor 1 (2 * m) = 2 * m + 1 := by
    intro m
    simpa [Nat.xor_comm] using (Nat.xor_one_of_even ⟨m, by ring⟩ : Nat.xor (2 * m) 1 = 2 * m + 1)
  have ha_even : ∀ m : ℕ, P1629407181523409821.a (2 * m) = ((6 * m + 2 : ℕ) : ℤ) := by
    intro m
    simp only [P1629407181523409821.a, P1629407181523409821.f1, SequenceMachineLib.memo_apply]
    rw [hxor_even m]
    push_cast
    ring
  have ha_odd : ∀ m : ℕ, P1629407181523409821.a (2 * m + 1) = ((6 * m + 3 : ℕ) : ℤ) := by
    intro m
    simp only [P1629407181523409821.a, P1629407181523409821.f1, SequenceMachineLib.memo_apply]
    rw [hxor_odd m]
    push_cast
    ring
  have hb0 : A047243.P5660519100337839406.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2, 3]
      (fun n a => a (n - 2) + 6)
      (show (0 : ℕ) < [2, 3].length by simp)
    simpa [A047243.P5660519100337839406.a] using h
  have hb1 : A047243.P5660519100337839406.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [2, 3]
      (fun n a => a (n - 2) + 6)
      (show (1 : ℕ) < [2, 3].length by simp)
    simpa [A047243.P5660519100337839406.a] using h
  have hb_rec : ∀ n : ℕ, 2 ≤ n → A047243.P5660519100337839406.a n =
      A047243.P5660519100337839406.a (n - 2) + 6 := by
    intro n hn
    have hle : [2, 3].length ≤ n := by simpa using hn
    have hlt : n - 2 < n := by omega
    have h := SequenceMachineLib.rec_of_le [2, 3]
      (fun n a => a (n - 2) + 6) hle
    simpa [A047243.P5660519100337839406.a, hlt] using h
  have hb_pair : ∀ m : ℕ, A047243.P5660519100337839406.a (2 * m) = 6 * m + 2 ∧
      A047243.P5660519100337839406.a (2 * m + 1) = 6 * m + 3 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hb0
      · simpa using hb1
    | succ m ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have heven : A047243.P5660519100337839406.a (2 * (m + 1)) = 6 * (m + 1) + 2 := by
        have h := hb_rec (2 * (m + 1)) (by omega)
        rw [show 2 * (m + 1) - 2 = 2 * m by omega, ih_even] at h
        rw [h]
        omega
      have hodd : A047243.P5660519100337839406.a (2 * (m + 1) + 1) = 6 * (m + 1) + 3 := by
        have h := hb_rec (2 * (m + 1) + 1) (by omega)
        rw [show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, ih_odd] at h
        rw [h]
        omega
      exact ⟨heven, hodd⟩
  have hA : A047243 (n + 1) = (A047243.P5660519100337839406.a n : ℤ) := by
    unfold A047243
    rw [Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with hev | hod
  · obtain ⟨m, hm⟩ := hev
    have hn_eq : n = 2 * m := by omega
    rw [hA, hn_eq, ha_even m, (hb_pair m).1]
  · obtain ⟨m, hm⟩ := hod
    rw [hA, hm, ha_odd m, (hb_pair m).2]
