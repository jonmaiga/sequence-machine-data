import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=2` -/
theorem A047286.P17114923534549712902.correct : A047286.P17114923534549712902.Spec := by
  have hf0 : P17114923534549712902.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3, 2] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by simp)
    simpa [A047286.P17114923534549712902.f1] using h
  have hf1 : P17114923534549712902.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3, 2] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by simp)
    simpa [A047286.P17114923534549712902.f1] using h
  have hf2 : P17114923534549712902.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3, 2] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by simp)
    simpa [A047286.P17114923534549712902.f1] using h
  have hf3 : P17114923534549712902.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3, 2] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by simp)
    simpa [A047286.P17114923534549712902.f1] using h
  have hf4 : P17114923534549712902.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3, 2] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by simp)
    simpa [A047286.P17114923534549712902.f1] using h
  have hg0 : P1797588909138045173.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [A047286.P1797588909138045173.a] using h
  have hg1 : P1797588909138045173.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [A047286.P1797588909138045173.a] using h
  have hg2 : P1797588909138045173.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [A047286.P1797588909138045173.a] using h
  have hg3 : P1797588909138045173.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [A047286.P1797588909138045173.a] using h
  have hg4 : P1797588909138045173.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [A047286.P1797588909138045173.a] using h
  have hfrec : ∀ k : ℕ, 5 ≤ k → P17114923534549712902.f1 k = P17114923534549712902.f1 (k - 4) ^ P17114923534549712902.f1 (k - 2) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 3, 2] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := k) (by simpa using hk)
    have h1 : k - 4 < k := by omega
    have h2 : k - 2 < k := by omega
    simpa [A047286.P17114923534549712902.f1, h1, h2] using h
  have hgrec : ∀ k : ℕ, 5 ≤ k → P1797588909138045173.a k = P1797588909138045173.a (k - 1) + P1797588909138045173.a (k - 4) - P1797588909138045173.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 4 < k := by omega
    have h3 : k - 5 < k := by omega
    simpa [A047286.P1797588909138045173.a, h1, h2, h3] using h
  have hfexp : ∀ k : ℕ, P17114923534549712902.f1 k = if k % 4 = 3 then 3 else if k ≠ 0 ∧ k % 4 = 0 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        rw [hfrec k hk5, ih (k - 4) (by omega), ih (k - 2) (by omega)]
        have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hmod with h | h | h | h
        · have ha : (k - 4) % 4 = 0 := by omega
          have hb : (k - 2) % 4 = 2 := by omega
          have hc : k - 4 ≠ 0 := by omega
          have hd : k - 2 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [h, ha, hb, hc, hd, hk0]
        · have ha : (k - 4) % 4 = 1 := by omega
          have hb : (k - 2) % 4 = 3 := by omega
          have hc : k - 4 ≠ 0 := by omega
          have hd : k - 2 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [h, ha, hb, hc, hd, hk0]
        · have ha : (k - 4) % 4 = 2 := by omega
          have hb : (k - 2) % 4 = 0 := by omega
          have hc : k - 4 ≠ 0 := by omega
          have hd : k - 2 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [h, ha, hb, hc, hd, hk0]
        · have ha : (k - 4) % 4 = 3 := by omega
          have hb : (k - 2) % 4 = 1 := by omega
          have hc : k - 4 ≠ 0 := by omega
          have hd : k - 2 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [h, ha, hb, hc, hd, hk0]
  have hper : ∀ k : ℕ, 5 ≤ k → P17114923534549712902.f1 k = P17114923534549712902.f1 (k - 4) := by
    intro k hk
    rw [hfexp k, hfexp (k - 4)]
    have hmod : (k - 4) % 4 = k % 4 := by omega
    have hc : k - 4 ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    simp [hmod, hc, hk0]
  have hsum : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1), P17114923534549712902.f1 j) : ℤ) = P1797588909138045173.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hg0, hg1, hg2, hg3, hg4]
      · have hn5 : 5 ≤ n := by omega
        have h1 := ih (n - 1) (by omega)
        have h4 := ih (n - 4) (by omega)
        have h5 := ih (n - 5) (by omega)
        have h1' : ((∑ j ∈ Finset.range n, P17114923534549712902.f1 j) : ℤ) = P1797588909138045173.a (n - 1) := by
          rwa [show (n - 1) + 1 = n by omega] at h1
        have e1 : ((∑ j ∈ Finset.range (n + 1), P17114923534549712902.f1 j) : ℤ) = ((∑ j ∈ Finset.range n, P17114923534549712902.f1 j) : ℤ) + (P17114923534549712902.f1 n : ℤ) := by
          rw [Finset.sum_range_succ]
        have e4 : ((∑ j ∈ Finset.range ((n - 4) + 1), P17114923534549712902.f1 j) : ℤ) = ((∑ j ∈ Finset.range ((n - 5) + 1), P17114923534549712902.f1 j) : ℤ) + (P17114923534549712902.f1 (n - 4) : ℤ) := by
          have hr : (n - 4) + 1 = (n - 5 + 1) + 1 := by omega
          have hr2 : n - 5 + 1 = n - 4 := by omega
          rw [hr, Finset.sum_range_succ, hr2]
        rw [e1, h1', hgrec n hn5, ← h4, ← h5, e4, hper n hn5]
        ring
  intro n
  have h := hsum n
  simp only [A047286.P17114923534549712902.a, A047286, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  exact h
