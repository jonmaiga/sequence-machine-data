import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[xor(3, and(1, n))]+n` -/
theorem A047280.P6977360086650928744.correct : A047280.P6977360086650928744.Spec := by
  unfold P6977360086650928744.Spec
  intro n
  have hf : ∀ j, P6977360086650928744.f1 j = if j % 2 = 0 then 3 else 2 := by
    intro j
    have hland : Nat.land 1 j = j % 2 := by simp
    have hlt : j % 2 < 2 := Nat.mod_lt j (by norm_num)
    by_cases h : j % 2 = 0
    · simp [P6977360086650928744.f1, hland, h]
    · have h1 : j % 2 = 1 := by omega
      simp [P6977360086650928744.f1, hland, h, h1]
  have hf_cons : ∀ k, P6977360086650928744.f1 (k + 1) + P6977360086650928744.f1 (k + 2) = 5 := by
    intro k
    rw [hf (k + 1), hf (k + 2)]
    have hklt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
    by_cases hk : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      have h2 : (k + 2) % 2 = 0 := by omega
      simp [h1, h2, hk]
    · have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 2) % 2 ≠ 0 := by omega
      simp [h1, h2, hk]
  have ha_eq : ∀ k, P6977360086650928744.a k = (∑ j ∈ Finset.range (k + 1), P6977360086650928744.f1 j) + k := by
    intro k
    simp [P6977360086650928744.a]
  have ha_succ : ∀ k, P6977360086650928744.a (k + 1) = P6977360086650928744.a k + P6977360086650928744.f1 (k + 1) + 1 := by
    intro k
    rw [ha_eq (k + 1), ha_eq k]
    simp only [Finset.sum_range_succ]
    omega
  have ha2 : ∀ k, P6977360086650928744.a (k + 2) = P6977360086650928744.a k + 7 := by
    intro k
    have h1 : P6977360086650928744.a (k + 2) = P6977360086650928744.a (k + 1) + P6977360086650928744.f1 (k + 2) + 1 := ha_succ (k + 1)
    have h2 := ha_succ k
    have h5 := hf_cons k
    omega
  have hB0 : P12146941231578351570.a 0 = 3 := by
    simp [P12146941231578351570.a, SequenceMachineLib.rec_of_lt]
  have hB : ∀ m, 1 ≤ m → P12146941231578351570.a m = (7 * (m + 1) : ℤ) - P12146941231578351570.a (m - 1) - 5 := by
    intro m hm
    have hlt : m - 1 < m := by omega
    have hrec := SequenceMachineLib.rec_of_le [(3 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) hm
    simpa [P12146941231578351570.a, hlt] using hrec
  have hB2 : ∀ k, P12146941231578351570.a (k + 2) = P12146941231578351570.a k + 7 := by
    intro k
    have h1 := hB (k + 1) (by omega)
    have h2 := hB (k + 2) (by omega)
    have e1 : k + 1 - 1 = k := by omega
    have e2 : k + 2 - 1 = k + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    push_cast at h1 h2
    omega
  have key : ∀ m, (P6977360086650928744.a m : ℤ) = P12146941231578351570.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
    · have ha0 : P6977360086650928744.a 0 = 3 := by simp [ha_eq 0, hf]
      rw [ha0, hB0]
      norm_num
    · have ha1 : P6977360086650928744.a 1 = 6 := by simp [ha_eq 1, Finset.sum_range_succ, hf]
      have hB1 : P12146941231578351570.a 1 = 6 := by
        have h := hB 1 (by omega)
        rw [show (1 : ℕ) - 1 = 0 by omega, hB0] at h
        omega
      rw [ha1, hB1]
      norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have ihk := ih k (by omega)
      rw [ha2 k, hB2 k]
      push_cast
      rw [ihk]
  rw [key n]
  simp [A047280]
