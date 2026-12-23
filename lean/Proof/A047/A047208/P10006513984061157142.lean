import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4^and(1, n)]-1` -/
theorem A047208.P10006513984061157142.correct : A047208.P10006513984061157142.Spec := by
  unfold P10006513984061157142.Spec
  intro n
  have hf : ∀ j, P10006513984061157142.f1 j = 1 + 3 * (j % 2) := by
    intro j
    have hland : Nat.land 1 j = j % 2 := by simp
    have hlt : j % 2 < 2 := Nat.mod_lt j (by norm_num)
    have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hcases with h | h
    · simp [P10006513984061157142.f1, hland, h]
    · simp [P10006513984061157142.f1, hland, h]
  have hpair : ∀ k, P10006513984061157142.f1 k + P10006513984061157142.f1 (k + 1) = 5 := by
    intro k
    have hlt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
    have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rw [hf k, hf (k + 1)]
    rcases hcases with h | h
    · have h1 : (k + 1) % 2 = 1 := by omega
      norm_num [h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      norm_num [h, h1]
  have main : ∀ m, P10006513984061157142.a m = (P14497428806713299572.a m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm2 : m < 2
      · interval_cases m
        · have hb0 : P14497428806713299572.a 0 = 0 := by
            have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (show (0 : ℕ) < ([0, 4] : List ℕ).length by decide)
            simp at h
            exact h
          have ha0 : P10006513984061157142.a 0 = 0 := by
            have e : P10006513984061157142.a 0 = ((∑ j ∈ Finset.range (0 + 1), P10006513984061157142.f1 j : ℕ) : ℤ) - 1 := by simp [P10006513984061157142.a]
            simp [e, Finset.sum_range_one, hf 0]
          simp [ha0, hb0]
        · have hb1 : P14497428806713299572.a 1 = 4 := by
            have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (show (1 : ℕ) < ([0, 4] : List ℕ).length by decide)
            simp at h
            exact h
          have ha1 : P10006513984061157142.a 1 = 4 := by
            have e : P10006513984061157142.a 1 = ((∑ j ∈ Finset.range (1 + 1), P10006513984061157142.f1 j : ℕ) : ℤ) - 1 := by simp [P10006513984061157142.a]
            simp [e, Finset.sum_range_succ, Finset.sum_range_one, hf 0, hf 1]
          simp [ha1, hb1]
      · have hm2' : 2 ≤ m := by omega
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have ihk := ih k (by omega)
        have hB : P14497428806713299572.a (k + 2) = P14497428806713299572.a k + 5 := by
          have hlen : ([0, 4] : List ℕ).length ≤ k + 2 := by
            have hl : ([0, 4] : List ℕ).length = 2 := rfl
            omega
          have h := SequenceMachineLib.rec_of_le ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) hlen
          have hk : k + 2 - 2 = k := by omega
          have hlt : k < k + 2 := by omega
          simp [hk, hlt] at h
          exact h
        have hL : P10006513984061157142.a (k + 2) = P10006513984061157142.a k + 5 := by
          have hp : P10006513984061157142.f1 (k + 1) + P10006513984061157142.f1 (k + 2) = 5 := hpair (k + 1)
          have e1 : P10006513984061157142.a (k + 2) = ((∑ j ∈ Finset.range (k + 2 + 1), P10006513984061157142.f1 j : ℕ) : ℤ) - 1 := by simp [P10006513984061157142.a]
          have e2 : P10006513984061157142.a k = ((∑ j ∈ Finset.range (k + 1), P10006513984061157142.f1 j : ℕ) : ℤ) - 1 := by simp [P10006513984061157142.a]
          have sa : (∑ j ∈ Finset.range (k + 2 + 1), P10006513984061157142.f1 j) = (∑ j ∈ Finset.range (k + 2), P10006513984061157142.f1 j) + P10006513984061157142.f1 (k + 2) := Finset.sum_range_succ _ _
          have sb : (∑ j ∈ Finset.range (k + 2), P10006513984061157142.f1 j) = (∑ j ∈ Finset.range (k + 1), P10006513984061157142.f1 j) + P10006513984061157142.f1 (k + 1) := Finset.sum_range_succ _ _
          rw [e1, e2, sa, sb]
          push_cast
          have hpz : (P10006513984061157142.f1 (k + 1) : ℤ) + (P10006513984061157142.f1 (k + 2) : ℤ) = 5 := by exact_mod_cast hp
          omega
        simp [hL, hB, ihk]
  have hA : A047208 (n + 1) = (P14497428806713299572.a n : ℤ) := by simp [A047208]
  rw [hA]
  exact main n
