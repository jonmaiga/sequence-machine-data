import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=2, a(4)=3` -/
theorem A047300.P14661392005743786632.correct : A047300.P14661392005743786632.Spec := by
  intro n
  have hf0 : P14661392005743786632.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by decide)
    simpa [P14661392005743786632.f1] using h
  have hf1v : P14661392005743786632.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by decide)
    simpa [P14661392005743786632.f1] using h
  have hf2v : P14661392005743786632.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by decide)
    simpa [P14661392005743786632.f1] using h
  have hf3v : P14661392005743786632.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by decide)
    simpa [P14661392005743786632.f1] using h
  have hf4v : P14661392005743786632.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by decide)
    simpa [P14661392005743786632.f1] using h
  have hf_rec : ∀ k, 5 ≤ k → P14661392005743786632.f1 k = P14661392005743786632.f1 (k - 4) ^ P14661392005743786632.f1 (k - 2) := by
    intro k hk
    have hlen : ([2, 1, 1, 2, 3] : List ℕ).length ≤ k := by
      show 5 ≤ k
      omega
    have h := SequenceMachineLib.rec_of_le ([2, 1, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := k) hlen
    have h1 : k - 4 < k := by omega
    have h2 : k - 2 < k := by omega
    simpa [P14661392005743786632.f1, h1, h2] using h
  have hclass : ∀ k, (k % 4 = 1 → P14661392005743786632.f1 k = 1) ∧ (k % 4 = 2 → P14661392005743786632.f1 k = 1) ∧ (k % 4 = 3 → P14661392005743786632.f1 k = 2) ∧ (k ≠ 0 → k % 4 = 0 → P14661392005743786632.f1 k = 3) ∧ (k = 0 → P14661392005743786632.f1 k = 2) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk5 : k < 5
    · interval_cases k <;> simp [hf0, hf1v, hf2v, hf3v, hf4v]
    · have hk5' : 5 ≤ k := by omega
      have hrec := hf_rec k hk5'
      have ih4 := ih (k - 4) (by omega)
      have ih2 := ih (k - 2) (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hmod
        rw [hrec]
        have hb : P14661392005743786632.f1 (k - 4) = 1 := ih4.1 (by omega)
        rw [hb]
        simp
      · intro hmod
        rw [hrec]
        have hb : P14661392005743786632.f1 (k - 4) = 1 := ih4.2.1 (by omega)
        rw [hb]
        simp
      · intro hmod
        rw [hrec]
        have hb : P14661392005743786632.f1 (k - 4) = 2 := ih4.2.2.1 (by omega)
        have he : P14661392005743786632.f1 (k - 2) = 1 := ih2.1 (by omega)
        rw [hb, he]
        norm_num
      · intro _ hmod
        rw [hrec]
        have hb : P14661392005743786632.f1 (k - 4) = 3 := ih4.2.2.2.1 (by omega) (by omega)
        have he : P14661392005743786632.f1 (k - 2) = 1 := ih2.2.1 (by omega)
        rw [hb, he]
        norm_num
      · intro hk0
        omega
  have hf_period : ∀ k, 5 ≤ k → P14661392005743786632.f1 k = P14661392005743786632.f1 (k - 4) := by
    intro k hk
    have hc := hclass k
    have hc4 := hclass (k - 4)
    have hm_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hm_cases with h | h | h | h
    · rw [hc.2.2.2.1 (by omega) h, hc4.2.2.2.1 (by omega) (by omega)]
    · rw [hc.1 h, hc4.1 (by omega)]
    · rw [hc.2.1 h, hc4.2.1 (by omega)]
    · rw [hc.2.2.1 h, hc4.2.2.1 (by omega)]
  have ha_succ : ∀ k, P14661392005743786632.a (k + 1) = P14661392005743786632.a k + P14661392005743786632.f1 (k + 1) := by
    intro k
    simp only [P14661392005743786632.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hb0 : A047300.P18184211925873026198.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb1v : A047300.P18184211925873026198.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb2v : A047300.P18184211925873026198.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb3v : A047300.P18184211925873026198.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb4v : A047300.P18184211925873026198.a 4 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047300.P18184211925873026198.a] using h
  have hb_rec : ∀ k, 5 ≤ k → A047300.P18184211925873026198.a k = A047300.P18184211925873026198.a (k - 1) + A047300.P18184211925873026198.a (k - 4) - A047300.P18184211925873026198.a (k - 5) := by
    intro k hk
    have hlen : ([2, 3, 4, 6, 9] : List ℤ).length ≤ k := by
      show 5 ≤ k
      omega
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) hlen
    have hm1 : k - 1 < k := by omega
    have hm4 : k - 4 < k := by omega
    have hm5 : k - 5 < k := by omega
    simpa [A047300.P18184211925873026198.a, hm1, hm4, hm5] using h
  have hmain : ∀ k, (P14661392005743786632.a k : ℤ) = A047300.P18184211925873026198.a k := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk5 : k < 5
    · interval_cases k <;> simp [P14661392005743786632.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1v, hf2v, hf3v, hf4v, hb0, hb1v, hb2v, hb3v, hb4v]
    · have hk5' : 5 ≤ k := by omega
      have e1 := ih (k - 1) (by omega)
      have e4 := ih (k - 4) (by omega)
      have e5 := ih (k - 5) (by omega)
      have hak : P14661392005743786632.a k = P14661392005743786632.a (k - 1) + P14661392005743786632.f1 k := by
        have h := ha_succ (k - 1)
        have e : k - 1 + 1 = k := by omega
        rw [e] at h
        exact h
      have hak4 : P14661392005743786632.a (k - 4) = P14661392005743786632.a (k - 5) + P14661392005743786632.f1 (k - 4) := by
        have h := ha_succ (k - 5)
        have e : k - 5 + 1 = k - 4 := by omega
        rw [e] at h
        exact h
      have hakZ : (P14661392005743786632.a k : ℤ) = (P14661392005743786632.a (k - 1) : ℤ) + (P14661392005743786632.f1 k : ℤ) := by
        simp [hak]
      have hak4Z : (P14661392005743786632.a (k - 4) : ℤ) = (P14661392005743786632.a (k - 5) : ℤ) + (P14661392005743786632.f1 (k - 4) : ℤ) := by
        simp [hak4]
      have hper := hf_period k hk5'
      rw [hb_rec k hk5', hakZ, ← e1, ← e4, ← e5, hak4Z, hper]
      ring
  simpa [A047300] using hmain n
