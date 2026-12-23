import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(n+1)²%3]+n` -/
theorem A047206.P1778644315267623709.correct : A047206.P1778644315267623709.Spec := by
  have hsucc : ∀ m, P1778644315267623709.a (m + 1) = P1778644315267623709.a m + P1778644315267623709.f1 (m + 1) + 1 := by
    intro m
    simp only [P1778644315267623709.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    ring
  have hper : ∀ k, P1778644315267623709.f1 (k + 4) = P1778644315267623709.f1 (k + 1) := by
    intro k
    simp only [P1778644315267623709.f1, SequenceMachineLib.memo_apply]
    have hmod : (k + 4 + 1) ≡ (k + 1 + 1) [MOD 3] := by
      show (k + 4 + 1) % 3 = (k + 1 + 1) % 3
      omega
    exact Nat.ModEq.pow 2 hmod
  have stepA : ∀ k, (P1778644315267623709.a (k + 4) : ℤ) = (P1778644315267623709.a (k + 3) : ℤ) + (P1778644315267623709.a (k + 1) : ℤ) - (P1778644315267623709.a k : ℤ) := by
    intro k
    have h1 : P1778644315267623709.a (k + 4) = P1778644315267623709.a (k + 3) + P1778644315267623709.f1 (k + 4) + 1 := hsucc (k + 3)
    have h2 : P1778644315267623709.a (k + 1) = P1778644315267623709.a k + P1778644315267623709.f1 (k + 1) + 1 := hsucc k
    have hp := hper k
    have hnat : P1778644315267623709.a (k + 4) + P1778644315267623709.a k = P1778644315267623709.a (k + 3) + P1778644315267623709.a (k + 1) := by omega
    have hz := congrArg (fun x : ℕ => (x : ℤ)) hnat
    push_cast at hz
    linarith
  have stepB : ∀ k, P5264832210253127635.a (k + 4) = P5264832210253127635.a (k + 3) + P5264832210253127635.a (k + 1) - P5264832210253127635.a k := by
    intro k
    have hlen : ([1, 3, 4, 6] : List ℤ).length ≤ k + 4 := by
      show 4 ≤ k + 4
      omega
    simp only [P5264832210253127635.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show k + 4 - 1 < k + 4 by omega), if_pos (show k + 4 - 3 < k + 4 by omega), if_pos (show k + 4 - 4 < k + 4 by omega), show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
  have hb0 : P5264832210253127635.a 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 0 < ([1, 3, 4, 6] : List ℤ).length by simp)
    simpa [P5264832210253127635.a] using h0
  have hb1 : P5264832210253127635.a 1 = 3 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 1 < ([1, 3, 4, 6] : List ℤ).length by simp)
    simpa [P5264832210253127635.a] using h0
  have hb2 : P5264832210253127635.a 2 = 4 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 2 < ([1, 3, 4, 6] : List ℤ).length by simp)
    simpa [P5264832210253127635.a] using h0
  have hb3 : P5264832210253127635.a 3 = 6 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 3 < ([1, 3, 4, 6] : List ℤ).length by simp)
    simpa [P5264832210253127635.a] using h0
  have ha0 : (P1778644315267623709.a 0 : ℤ) = 1 := by
    simp only [P1778644315267623709.a, P1778644315267623709.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    norm_num
  have ha1 : (P1778644315267623709.a 1 : ℤ) = 3 := by
    simp only [P1778644315267623709.a, P1778644315267623709.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    norm_num
  have ha2 : (P1778644315267623709.a 2 : ℤ) = 4 := by
    simp only [P1778644315267623709.a, P1778644315267623709.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    norm_num
  have ha3 : (P1778644315267623709.a 3 : ℤ) = 6 := by
    simp only [P1778644315267623709.a, P1778644315267623709.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    norm_num
  have key : ∀ n, (P1778644315267623709.a n : ℤ) = P5264832210253127635.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · push_neg at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [stepA k, stepB k, ih (k + 3) (by omega), ih (k + 1) (by omega), ih k (by omega)]
  intro n
  rw [key n]
  simp only [A047206]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
