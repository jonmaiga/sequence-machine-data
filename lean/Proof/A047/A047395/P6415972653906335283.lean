import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, n+1)+1]-2` -/
theorem A047395.P6415972653906335283.correct : A047395.P6415972653906335283.Spec := by
  have hA : ∀ k : ℕ, P6415972653906335283.a k =
      ((∑ j ∈ Finset.range (k + 1), P6415972653906335283.f1 j : ℕ) : ℤ) - 2 := by
    intro k
    simp only [P6415972653906335283.a, SequenceMachineLib.memo_apply]
  have hf1 : ∀ j : ℕ, P6415972653906335283.f1 j = Nat.gcd 3 (j + 1) + 1 := by
    intro j
    simp only [P6415972653906335283.f1, SequenceMachineLib.memo_apply]
  have hgcd : ∀ x : ℕ, Nat.gcd 3 (x + 3) = Nat.gcd 3 x := by
    intro x
    rw [Nat.gcd_rec 3 (x + 3), Nat.gcd_rec 3 x, Nat.add_mod_right x 3]
  have hper : ∀ j : ℕ, P6415972653906335283.f1 (j + 3) = P6415972653906335283.f1 j := by
    intro j
    rw [hf1 (j + 3), hf1 j]
    have e : j + 3 + 1 = j + 1 + 3 := by ring
    rw [e, hgcd (j + 1)]
  have hstep : ∀ k : ℕ, 1 ≤ k → P6415972653906335283.a k =
      P6415972653906335283.a (k - 1) + (P6415972653906335283.f1 k : ℤ) := by
    intro k hk
    rw [hA k, hA (k - 1)]
    have e : k - 1 + 1 = k := by omega
    rw [e, Finset.sum_range_succ]
    push_cast
    ring
  have hLrec : ∀ n : ℕ, 4 ≤ n → P6415972653906335283.a n =
      P6415972653906335283.a (n - 1) + P6415972653906335283.a (n - 3) -
      P6415972653906335283.a (n - 4) := by
    intro n hn
    have s1 := hstep n (by omega)
    have s2 := hstep (n - 3) (by omega)
    have e1 : n - 3 - 1 = n - 4 := by omega
    rw [e1] at s2
    have hf_eq : P6415972653906335283.f1 n = P6415972653906335283.f1 (n - 3) := by
      have h := hper (n - 3)
      have e : n - 3 + 3 = n := by omega
      rw [e] at h
      exact h
    rw [s1, hf_eq, s2]
    ring
  have hB_eq : ∀ k : ℕ, A047395 (k + 1) =
      A047395.P2627764212287270210.a k := by
    intro k
    simp [A047395]
  have hb_rec : ∀ n : ℕ, 4 ≤ n → A047395.P2627764212287270210.a n =
      A047395.P2627764212287270210.a (n - 1) + A047395.P2627764212287270210.a (n - 3) -
      A047395.P2627764212287270210.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 6, 8] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simp only [A047395.P2627764212287270210.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hb0 : A047395.P2627764212287270210.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047395.P2627764212287270210.a] using h
  have hb1 : A047395.P2627764212287270210.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047395.P2627764212287270210.a] using h
  have hb2 : A047395.P2627764212287270210.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047395.P2627764212287270210.a] using h
  have hb3 : A047395.P2627764212287270210.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047395.P2627764212287270210.a] using h
  have hL0 : P6415972653906335283.a 0 = 0 := by
    rw [hA 0]
    norm_num [hf1, Finset.sum_range_succ]
  have hs1 := hstep 1 (by norm_num)
  have hs2 := hstep 2 (by norm_num)
  have hs3 := hstep 3 (by norm_num)
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  rw [hB_eq n]
  by_cases hn : n < 4
  · interval_cases n <;>
      simp [hs1, hs2, hs3, hL0, hf1, hb0, hb1, hb2, hb3] <;>
      norm_num [hf1]
  · have hn4 : 4 ≤ n := by omega
    rw [hb_rec n hn4, hLrec n hn4, ← hB_eq (n - 1), ← hB_eq (n - 3), ← hB_eq (n - 4),
      ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
