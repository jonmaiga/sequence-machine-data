import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-5))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1, a(4)=1, a(5)=2` -/
theorem A047367.P4364419002465457520.correct : A047367.P4364419002465457520.Spec := by
  intro n
  have hf0v : P4364419002465457520.f1 0 = 0 := by
    have hlen : (0 : ℕ) < ([0, 1, 2, 1, 1, 2] : List ℕ).length := by
      show (0 : ℕ) < 6
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 1, 2] (fun n f => f (n - 5)) (n := 0) hlen
    simpa [P4364419002465457520.f1] using h
  have hf1v : P4364419002465457520.f1 1 = 1 := by
    have hlen : (1 : ℕ) < ([0, 1, 2, 1, 1, 2] : List ℕ).length := by
      show (1 : ℕ) < 6
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 1, 2] (fun n f => f (n - 5)) (n := 1) hlen
    simpa [P4364419002465457520.f1] using h
  have hf2v : P4364419002465457520.f1 2 = 2 := by
    have hlen : (2 : ℕ) < ([0, 1, 2, 1, 1, 2] : List ℕ).length := by
      show (2 : ℕ) < 6
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 1, 2] (fun n f => f (n - 5)) (n := 2) hlen
    simpa [P4364419002465457520.f1] using h
  have hf3v : P4364419002465457520.f1 3 = 1 := by
    have hlen : (3 : ℕ) < ([0, 1, 2, 1, 1, 2] : List ℕ).length := by
      show (3 : ℕ) < 6
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 1, 2] (fun n f => f (n - 5)) (n := 3) hlen
    simpa [P4364419002465457520.f1] using h
  have hf4v : P4364419002465457520.f1 4 = 1 := by
    have hlen : (4 : ℕ) < ([0, 1, 2, 1, 1, 2] : List ℕ).length := by
      show (4 : ℕ) < 6
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 1, 2] (fun n f => f (n - 5)) (n := 4) hlen
    simpa [P4364419002465457520.f1] using h
  have hf5v : P4364419002465457520.f1 5 = 2 := by
    have hlen : (5 : ℕ) < ([0, 1, 2, 1, 1, 2] : List ℕ).length := by
      show (5 : ℕ) < 6
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 1, 2] (fun n f => f (n - 5)) (n := 5) hlen
    simpa [P4364419002465457520.f1] using h
  have hper : ∀ k : ℕ, 1 ≤ k → P4364419002465457520.f1 (k + 5) = P4364419002465457520.f1 k := by
    intro k hk
    have hlen : ([0, 1, 2, 1, 1, 2] : List ℕ).length ≤ k + 5 := by
      show 6 ≤ k + 5
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 2, 1, 1, 2] (fun n f => f (n - 5)) (n := k + 5) hlen
    have hsub : k + 5 - 5 = k := by omega
    have hklt : k < k + 5 := by omega
    simpa [P4364419002465457520.f1, hsub, hklt] using h
  have hfexp : ∀ m : ℕ, 1 ≤ m → P4364419002465457520.f1 m = if m % 5 = 0 ∨ m % 5 = 2 then 2 else 1 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih hm
    by_cases hm5 : m ≤ 5
    · interval_cases m <;> norm_num [hf1v, hf2v, hf3v, hf4v, hf5v]
    · have hper' := hper (m - 5) (by omega)
      have hm_eq : m - 5 + 5 = m := by omega
      rw [hm_eq] at hper'
      rw [hper', ih (m - 5) (by omega) (by omega)]
      have hmod : (m - 5) % 5 = m % 5 := by omega
      rw [hmod]
  have hblock : ∀ k : ℕ, 1 ≤ k → P4364419002465457520.f1 k + P4364419002465457520.f1 (k + 1) + P4364419002465457520.f1 (k + 1 + 1) + P4364419002465457520.f1 (k + 1 + 1 + 1) + P4364419002465457520.f1 (k + 1 + 1 + 1 + 1) = 7 := by
    intro k hk
    rw [hfexp k hk, hfexp (k + 1) (by omega), hfexp (k + 1 + 1) (by omega), hfexp (k + 1 + 1 + 1) (by omega), hfexp (k + 1 + 1 + 1 + 1) (by omega)]
    have hc : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hc with h | h | h | h | h
    · have e1 : (k + 1) % 5 = 1 := by omega
      have e2 : (k + 1 + 1) % 5 = 2 := by omega
      have e3 : (k + 1 + 1 + 1) % 5 = 3 := by omega
      have e4 : (k + 1 + 1 + 1 + 1) % 5 = 4 := by omega
      norm_num [h, e1, e2, e3, e4]
    · have e1 : (k + 1) % 5 = 2 := by omega
      have e2 : (k + 1 + 1) % 5 = 3 := by omega
      have e3 : (k + 1 + 1 + 1) % 5 = 4 := by omega
      have e4 : (k + 1 + 1 + 1 + 1) % 5 = 0 := by omega
      norm_num [h, e1, e2, e3, e4]
    · have e1 : (k + 1) % 5 = 3 := by omega
      have e2 : (k + 1 + 1) % 5 = 4 := by omega
      have e3 : (k + 1 + 1 + 1) % 5 = 0 := by omega
      have e4 : (k + 1 + 1 + 1 + 1) % 5 = 1 := by omega
      norm_num [h, e1, e2, e3, e4]
    · have e1 : (k + 1) % 5 = 4 := by omega
      have e2 : (k + 1 + 1) % 5 = 0 := by omega
      have e3 : (k + 1 + 1 + 1) % 5 = 1 := by omega
      have e4 : (k + 1 + 1 + 1 + 1) % 5 = 2 := by omega
      norm_num [h, e1, e2, e3, e4]
    · have e1 : (k + 1) % 5 = 0 := by omega
      have e2 : (k + 1 + 1) % 5 = 1 := by omega
      have e3 : (k + 1 + 1 + 1) % 5 = 2 := by omega
      have e4 : (k + 1 + 1 + 1 + 1) % 5 = 3 := by omega
      norm_num [h, e1, e2, e3, e4]
  have hkey : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1), P4364419002465457520.f1 j : ℕ) : ℤ) = ⌊(7 * (n : ℚ) + 1) / 5⌋ := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;> simp [Finset.sum_range_succ, hf0v, hf1v, hf2v, hf3v, hf4v] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 + 1 + 1 + 1 + 1 := ⟨n - 5, by omega⟩
      have hm := ih m (by omega)
      have hsum : (∑ j ∈ Finset.range (m + 1 + 1 + 1 + 1 + 1 + 1), P4364419002465457520.f1 j) = (∑ j ∈ Finset.range (m + 1), P4364419002465457520.f1 j) + (P4364419002465457520.f1 (m + 1) + P4364419002465457520.f1 (m + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1 + 1 + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have hblock' : P4364419002465457520.f1 (m + 1) + P4364419002465457520.f1 (m + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1 + 1 + 1) = 7 := hblock (m + 1) (by omega)
      have hcastblock : (((P4364419002465457520.f1 (m + 1) + P4364419002465457520.f1 (m + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1 + 1) + P4364419002465457520.f1 (m + 1 + 1 + 1 + 1 + 1)) : ℕ) : ℤ) = (P4364419002465457520.f1 (m + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1 + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1 + 1 + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1 + 1 + 1 + 1) : ℤ) := by
        simp only [Nat.cast_add]
      have hblockZ : (P4364419002465457520.f1 (m + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1 + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1 + 1 + 1) : ℤ) + (P4364419002465457520.f1 (m + 1 + 1 + 1 + 1 + 1) : ℤ) = 7 := by
        exact_mod_cast hblock'
      have hfloor : ⌊(7 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 1) / 5⌋ = ⌊(7 * (m : ℚ) + 1) / 5⌋ + 7 := by
        have heq : (7 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 1) / 5 = ((7 * (m : ℚ) + 1) / 5) + ((7 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [heq, Int.floor_add_intCast]
      rw [hsum, Nat.cast_add, hcastblock, hblockZ, hm, hfloor]
  have ha : P4364419002465457520.a n = ∑ j ∈ Finset.range (n + 1), P4364419002465457520.f1 j := by
    simp only [P4364419002465457520.a, SequenceMachineLib.memo_apply]
  have hrhs : A047367 (n + 1) = ⌊(7 * (n : ℚ) + 1) / 5⌋ := by
    simp only [A047367, A047367.P229363764808022562.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [ha, hrhs]
  exact hkey n
