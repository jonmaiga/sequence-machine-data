import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=1, a(5)=1` -/
theorem A047263.P7224424095434399141.correct : A047263.P7224424095434399141.Spec := by
  have hf : ∀ k : ℕ, P7224424095434399141.f1 k = if k = 0 then 0 else if k % 5 = 3 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 6
      · interval_cases k
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 2, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by simp)
          simpa [P7224424095434399141.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 2, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by simp)
          simpa [P7224424095434399141.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 2, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by simp)
          simpa [P7224424095434399141.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 2, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by simp)
          simpa [P7224424095434399141.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 2, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by simp)
          simpa [P7224424095434399141.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 2, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by simp)
          simpa [P7224424095434399141.f1] using h
      · have hk6 : 6 ≤ k := by omega
        have hrec : P7224424095434399141.f1 k = P7224424095434399141.f1 (k - 5) ^ P7224424095434399141.f1 (k - 1) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 2, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := k) (by simp; omega)
          simpa [P7224424095434399141.f1, show k - 5 < k by omega, show k - 1 < k by omega] using h
        rw [hrec, IH (k - 5) (by omega), IH (k - 1) (by omega)]
        have hk0 : k ≠ 0 := by omega
        have h50 : k - 5 ≠ 0 := by omega
        have h10 : k - 1 ≠ 0 := by omega
        by_cases h3 : k % 5 = 3
        · have e1 : (k - 5) % 5 = 3 := by omega
          have e2 : (k - 1) % 5 ≠ 3 := by omega
          simp [hk0, h50, h10, e1, e2, h3]
        · have e1 : (k - 5) % 5 ≠ 3 := by omega
          simp [hk0, h50, h10, e1, h3]
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (P7224424095434399141.f1 j : ℤ)) = ((n : ℤ) + 1) + ⌊((n : ℚ) - 3) / 5⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n
        · norm_num [Finset.sum_range_succ, hf]
        · norm_num [Finset.sum_range_succ, hf]
        · norm_num [Finset.sum_range_succ, hf]
        · norm_num [Finset.sum_range_succ, hf]
        · norm_num [Finset.sum_range_succ, hf]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have IHm := IH m (by omega)
        have hmcase : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
          have hlt : m % 5 < 5 := Nat.mod_lt m (by norm_num)
          omega
        have hfblock : P7224424095434399141.f1 (m + 1) + P7224424095434399141.f1 (m + 2) + P7224424095434399141.f1 (m + 3) + P7224424095434399141.f1 (m + 4) + P7224424095434399141.f1 (m + 5) = 6 := by
          rcases hmcase with hm | hm | hm | hm | hm
          · simp [hf, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 5 ≠ 0 by omega]
            split_ifs <;> omega
          · simp [hf, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 5 ≠ 0 by omega]
            split_ifs <;> omega
          · simp [hf, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 5 ≠ 0 by omega]
            split_ifs <;> omega
          · simp [hf, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 5 ≠ 0 by omega]
            split_ifs <;> omega
          · simp [hf, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 5 ≠ 0 by omega]
            split_ifs <;> omega
        have hblockNat : (∑ j ∈ Finset.range (m + 5 + 1), P7224424095434399141.f1 j) = (∑ j ∈ Finset.range (m + 1), P7224424095434399141.f1 j) + 6 := by
          have e : m + 5 + 1 = (m + 1 + 1 + 1 + 1 + 1) + 1 := by ring
          rw [e]
          simp only [Finset.sum_range_succ]
          omega
        have hblockZ : (∑ j ∈ Finset.range (m + 5 + 1), (P7224424095434399141.f1 j : ℤ)) = (∑ j ∈ Finset.range (m + 1), (P7224424095434399141.f1 j : ℤ)) + 6 := by
          have hcast := congrArg (fun x : ℕ => (x : ℤ)) hblockNat
          push_cast at hcast
          exact hcast
        have harg : (((m + 5 : ℕ) : ℚ) - 3) / 5 = ((m : ℚ) - 3) / 5 + 1 := by
          push_cast
          ring
        rw [hblockZ, IHm, harg, Int.floor_add_one]
        push_cast
        ring
  intro n
  simp only [A047263.P7224424095434399141.a, A047263, A047263.P10177617567604490545.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  rw [hsum n]
