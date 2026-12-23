import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[∑[n]]%2]+n` -/
theorem A047203.P11000474791033282578.correct : A047203.P11000474791033282578.Spec := by
  intro n
  have hf3val : ∀ m, P11000474791033282578.f3 m = m := by
    intro m
    simp only [P11000474791033282578.f3, SequenceMachineLib.memo_apply]
  have hf2succ : ∀ m, P11000474791033282578.f2 (m + 1) = P11000474791033282578.f2 m + (m + 1) := by
    intro m
    simp only [P11000474791033282578.f2, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf3val]
  have hpat : ∀ n, P11000474791033282578.f2 n % 2 = (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0) ∧ (∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) % 2 = (if n % 4 = 1 then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      constructor <;> simp [P11000474791033282578.f2, P11000474791033282578.f3]
    | succ n ih =>
      obtain ⟨hf2par, hSpar⟩ := ih
      have hsucc := hf2succ n
      have hsum : (∑ j ∈ Finset.range (n + 1 + 1), P11000474791033282578.f2 j) = (∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) + P11000474791033282578.f2 (n + 1) := Finset.sum_range_succ _ _
      have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hcases with h | h | h | h
      · have hf : P11000474791033282578.f2 n % 2 = 0 := by simpa [h] using hf2par
        have hs : (∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) % 2 = 0 := by simpa [h] using hSpar
        have hm : (n + 1) % 4 = 1 := by omega
        have hfnext : P11000474791033282578.f2 (n + 1) % 2 = 1 := by omega
        constructor
        · simpa [hm] using hfnext
        · rw [hsum]
          have hgoal : ((∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) + P11000474791033282578.f2 (n + 1)) % 2 = 1 := by omega
          simpa [hm] using hgoal
      · have hf : P11000474791033282578.f2 n % 2 = 1 := by simpa [h] using hf2par
        have hs : (∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) % 2 = 1 := by simpa [h] using hSpar
        have hm : (n + 1) % 4 = 2 := by omega
        have hfnext : P11000474791033282578.f2 (n + 1) % 2 = 1 := by omega
        constructor
        · simpa [hm] using hfnext
        · rw [hsum]
          have hgoal : ((∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) + P11000474791033282578.f2 (n + 1)) % 2 = 0 := by omega
          simpa [hm] using hgoal
      · have hf : P11000474791033282578.f2 n % 2 = 1 := by simpa [h] using hf2par
        have hs : (∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) % 2 = 0 := by simpa [h] using hSpar
        have hm : (n + 1) % 4 = 3 := by omega
        have hfnext : P11000474791033282578.f2 (n + 1) % 2 = 0 := by omega
        constructor
        · simpa [hm] using hfnext
        · rw [hsum]
          have hgoal : ((∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) + P11000474791033282578.f2 (n + 1)) % 2 = 0 := by omega
          simpa [hm] using hgoal
      · have hf : P11000474791033282578.f2 n % 2 = 0 := by simpa [h] using hf2par
        have hs : (∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) % 2 = 0 := by simpa [h] using hSpar
        have hm : (n + 1) % 4 = 0 := by omega
        have hfnext : P11000474791033282578.f2 (n + 1) % 2 = 0 := by omega
        constructor
        · simpa [hm] using hfnext
        · rw [hsum]
          have hgoal : ((∑ j ∈ Finset.range (n + 1), P11000474791033282578.f2 j) + P11000474791033282578.f2 (n + 1)) % 2 = 0 := by omega
          simpa [hm] using hgoal
  have hf1 : ∀ m, P11000474791033282578.f1 m = (if m % 4 = 1 then 1 else 0) := by
    intro m
    simp only [P11000474791033282578.f1, SequenceMachineLib.memo_apply]
    exact (hpat m).2
  have hasucc : ∀ m, P11000474791033282578.a (m + 1) = P11000474791033282578.a m + 1 + P11000474791033282578.f1 (m + 1) := by
    intro m
    simp only [P11000474791033282578.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    omega
  have haform : ∀ m, P11000474791033282578.a m = m + (m + 3) / 4 := by
    intro m
    induction m with
    | zero =>
      simp only [P11000474791033282578.a, SequenceMachineLib.memo_apply, Finset.sum_range_one]
      simp [hf1 0]
    | succ m ih =>
      rw [hasucc m, ih, hf1 (m + 1)]
      by_cases h : (m + 1) % 4 = 1 <;> simp [h] <;> omega
  have hB : ∀ m, P9378854928714187791.a m = (m : ℤ) + (((m + 3) / 4 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm5 : m < 5
      · have hseed := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ) (fun k b => b (k - 1) + b (k - 4) - b (k - 5)) (show m < ([0, 2, 3, 4, 5] : List ℤ).length by simpa using hm5)
        interval_cases m <;> simp only [P9378854928714187791.a] <;> rw [hseed] <;> (first | rfl | norm_num | simp)
      · have hm5' : 5 ≤ m := by omega
        have hrec : P9378854928714187791.a m = P9378854928714187791.a (m - 1) + P9378854928714187791.a (m - 4) - P9378854928714187791.a (m - 5) := by
          have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 5] : List ℤ) (fun k b => b (k - 1) + b (k - 4) - b (k - 5)) (show ([0, 2, 3, 4, 5] : List ℤ).length ≤ m by simpa using hm5')
          simp only [P9378854928714187791.a]
          rw [h]
          simp [show m - 1 < m by omega, show m - 4 < m by omega, show m - 5 < m by omega]
        rw [hrec, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega)]
        omega
  have hAeq : A047203 (n + 1) = P9378854928714187791.a n := by
    simp only [A047203]
    rw [show n + 1 - 1 = n by omega]
  rw [hAeq, haform n, hB n, Nat.cast_add]
