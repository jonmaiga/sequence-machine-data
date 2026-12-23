import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, n)+n+2+n` -/
theorem A047230.P18436820301986617490.correct : A047230.P18436820301986617490.Spec := by
  have hb0 : P12586353145580073766.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by simp)
    simp only [P12586353145580073766.a]
    exact h
  have hbn : ∀ n, 1 ≤ n → P12586353145580073766.a n = 6 * (n : ℤ) + 1 - P12586353145580073766.a (n - 1) := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := n) (by simpa using hn)
    simp only [P12586353145580073766.a]
    rw [h]
    simp only [hlt, if_true]
    push_cast
    ring
  have hc_even : ∀ n, Even n → (P18436820301986617490.a n : ℤ) = 3 * (n : ℤ) + 3 := by
    intro n hn
    have hx : Nat.xor 1 n = n + 1 := by
      simpa [Nat.xor_comm] using Nat.xor_one_of_even hn
    simp only [P18436820301986617490.a, SequenceMachineLib.memo_apply, hx]
    omega
  have hc_odd : ∀ n, Odd n → (P18436820301986617490.a n : ℤ) = 3 * (n : ℤ) + 1 := by
    intro n hn
    obtain ⟨k, hk⟩ := hn
    have hn1 : 1 ≤ n := by omega
    have hmeven : Even (n - 1) := ⟨k, by omega⟩
    have hm : Nat.xor 1 (n - 1) = n := by
      have hm0 : Nat.xor 1 (n - 1) = (n - 1) + 1 := by
        simpa [Nat.xor_comm] using Nat.xor_one_of_even hmeven
      omega
    have hx : Nat.xor 1 n = n - 1 := by
      have h2 : Nat.xor 1 (Nat.xor 1 (n - 1)) = n - 1 := by simp [← Nat.xor_assoc]
      rw [hm] at h2
      exact h2
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    simp only [P18436820301986617490.a, SequenceMachineLib.memo_apply, hx]
    omega
  have key : ∀ n, (P18436820301986617490.a n : ℤ) = P12586353145580073766.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    rcases Nat.even_or_odd n with hpar | hpar
    · rw [hc_even n hpar]
      by_cases hn0 : n = 0
      · subst hn0
        simp [hb0]
      · obtain ⟨k, hk⟩ := hpar
        have hn1 : 1 ≤ n := by omega
        have hodd : Odd (n - 1) := ⟨k - 1, by omega⟩
        rw [hbn n hn1, ← ih (n - 1) (by omega), hc_odd (n - 1) hodd]
        have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        omega
    · rw [hc_odd n hpar]
      obtain ⟨k, hk⟩ := hpar
      have hn1 : 1 ≤ n := by omega
      have heven : Even (n - 1) := ⟨k, by omega⟩
      rw [hbn n hn1, ← ih (n - 1) (by omega), hc_even (n - 1) heven]
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      omega
  intro n
  exact key n
