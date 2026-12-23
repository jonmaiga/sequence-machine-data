import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, dr(3*n²))]` -/
theorem A047281.P1864076910991794469.correct : A047281.P1864076910991794469.Spec := by
  intro n
  have hf1 : ∀ k, P1864076910991794469.f1 k =
      if k = 0 then 0 else if k % 3 = 0 then 1 else 3 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp [P1864076910991794469.f1, SequenceMachineLib.digitalRoot]
    · have hkpos : 0 < k := by omega
      have hkC : (3 * (k : ℤ) ^ 2) ≠ 0 := by
        have hkposZ : (0 : ℤ) < k := by exact_mod_cast hkpos
        have hpos : (0 : ℤ) < 3 * (k : ℤ) ^ 2 :=
          mul_pos (by norm_num) (pow_pos hkposZ 2)
        exact ne_of_gt hpos
      have hdr : SequenceMachineLib.digitalRoot (3 * (k : ℤ) ^ 2) =
          1 + (3 * k ^ 2 - 1) % 9 := by
        have han : (3 * (k : ℤ) ^ 2).natAbs = 3 * k ^ 2 := by
          have hcast : (3 * (k : ℤ) ^ 2) = ((3 * k ^ 2 : ℕ) : ℤ) := by
            push_cast
            ring
          rw [hcast, Int.natAbs_natCast]
        unfold SequenceMachineLib.digitalRoot
        rw [if_neg hkC, han]
      have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hk3 with h | h | h
      · obtain ⟨s, hs⟩ : ∃ s, k = 3 * s := ⟨k / 3, by omega⟩
        have hspos : 1 ≤ s := by omega
        have hsq : k ^ 2 = 9 * s ^ 2 := by rw [hs]; ring
        have hs2 : 1 ≤ s ^ 2 := by
          have hmul : 1 * 1 ≤ s * s := Nat.mul_le_mul hspos hspos
          simpa [pow_two] using hmul
        have heq : 3 * k ^ 2 - 1 = 9 * (3 * s ^ 2 - 1) + 8 := by
          rw [hsq]; omega
        have ht : (3 * k ^ 2 - 1) % 9 = 8 := by rw [heq]; omega
        have hland : Nat.land 3 (SequenceMachineLib.digitalRoot (3 * (k : ℤ) ^ 2)) = 1 := by
          rw [hdr, ht]; decide
        simp only [P1864076910991794469.f1, SequenceMachineLib.memo_apply, hland]
        simp [hk0, h]
      · obtain ⟨s, hs⟩ : ∃ s, k = 3 * s + 1 := ⟨k / 3, by omega⟩
        have hsq : k ^ 2 = 9 * s ^ 2 + 6 * s + 1 := by rw [hs]; ring
        have heq : 3 * k ^ 2 - 1 = 9 * (3 * s ^ 2 + 2 * s) + 2 := by
          rw [hsq]; omega
        have ht : (3 * k ^ 2 - 1) % 9 = 2 := by rw [heq]; omega
        have hland : Nat.land 3 (SequenceMachineLib.digitalRoot (3 * (k : ℤ) ^ 2)) = 3 := by
          rw [hdr, ht]; decide
        simp only [P1864076910991794469.f1, SequenceMachineLib.memo_apply, hland]
        simp [hk0, h]
      · obtain ⟨s, hs⟩ : ∃ s, k = 3 * s + 2 := ⟨k / 3, by omega⟩
        have hsq : k ^ 2 = 9 * s ^ 2 + 12 * s + 4 := by rw [hs]; ring
        have heq : 3 * k ^ 2 - 1 = 9 * (3 * s ^ 2 + 4 * s + 1) + 2 := by
          rw [hsq]; omega
        have ht : (3 * k ^ 2 - 1) % 9 = 2 := by rw [heq]; omega
        have hland : Nat.land 3 (SequenceMachineLib.digitalRoot (3 * (k : ℤ) ^ 2)) = 3 := by
          rw [hdr, ht]; decide
        simp only [P1864076910991794469.f1, SequenceMachineLib.memo_apply, hland]
        simp [hk0, h]
  have ha_nat : ∀ m, P1864076910991794469.a m = 3 * m - 2 * (m / 3) := by
    intro m
    induction m with
    | zero =>
      simp [P1864076910991794469.a, hf1]
    | succ k ih =>
      have hsucc : P1864076910991794469.a (k + 1) =
          P1864076910991794469.a k + P1864076910991794469.f1 (k + 1) := by
        simp only [P1864076910991794469.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsucc, ih, hf1 (k + 1)]
      by_cases hc : (k + 1) % 3 = 0
      · rw [if_neg (by omega), if_pos hc]; omega
      · rw [if_neg (by omega), if_neg hc]; omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    have h1 : 3 * (n / 3) ≤ n := by omega
    have h2 : n < 3 * (n / 3) + 3 := by omega
    have h1q : (3 : ℚ) * ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
    have h2q : (n : ℚ) < (3 : ℚ) * ((n / 3 : ℕ) : ℚ) + 3 := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  show ((P1864076910991794469.a n : ℕ) : ℤ) = A047281 (n + 1)
  simp only [A047281]
  rw [show n + 1 - 1 = n by omega]
  simp only [A047281.P516580499956932432.a, SequenceMachineLib.memo_apply]
  rw [ha_nat n, hfloor]
  have hle : 2 * (n / 3) ≤ 3 * n := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring
