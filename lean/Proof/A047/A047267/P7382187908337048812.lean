import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(6*n)%4]` -/
theorem A047267.P7382187908337048812.correct : A047267.P7382187908337048812.Spec := by
  intro n
  have hf_eq : ∀ j : ℕ, j ≠ 0 →
      P7382187908337048812.f1 j =
        if j % 3 = 1 then 2 else if j % 3 = 2 then 3 else 1 := by
    intro j hj
    have hne : (6 * (j : ℤ)) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · norm_num
      · exact_mod_cast hj
    have habs : (6 * (j : ℤ)).natAbs = 6 * j := by
      simp [Int.natAbs_mul]
    unfold P7382187908337048812.f1
    simp only [SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne, habs]
    have hmodlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
    have hcases : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hcases with h | h | h
    · rw [if_neg (by omega), if_neg (by omega)]
      omega
    · rw [if_pos h]
      omega
    · rw [if_neg (by omega), if_pos h]
      omega
  have hf0 : P7382187908337048812.f1 0 = 0 := by
    simp [P7382187908337048812.f1, SequenceMachineLib.digitalRoot]
  have hf_1 : P7382187908337048812.f1 1 = 2 := by
    rw [hf_eq 1 (by norm_num)]
    norm_num
  have hf_2 : P7382187908337048812.f1 2 = 3 := by
    rw [hf_eq 2 (by norm_num)]
    norm_num
  have hf_3 : P7382187908337048812.f1 3 = 1 := by
    rw [hf_eq 3 (by norm_num)]
    norm_num
  have ha_eq : ∀ k : ℕ, P7382187908337048812.a k =
      ∑ j ∈ Finset.range (k + 1), P7382187908337048812.f1 j := by
    intro k
    simp only [P7382187908337048812.a, SequenceMachineLib.memo_apply]
  have ha_succ : ∀ k : ℕ, P7382187908337048812.a (k + 1) =
      P7382187908337048812.a k + P7382187908337048812.f1 (k + 1) := by
    intro k
    rw [ha_eq (k + 1), ha_eq k]
    exact Finset.sum_range_succ _ _
  have hb0 : P9445888636316524669.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 0 < ([0, 2, 5, 6] : List ℤ).length by decide)
    exact h
  have hb1 : P9445888636316524669.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 1 < ([0, 2, 5, 6] : List ℤ).length by decide)
    exact h
  have hb2 : P9445888636316524669.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 2 < ([0, 2, 5, 6] : List ℤ).length by decide)
    exact h
  have hb3 : P9445888636316524669.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 3 < ([0, 2, 5, 6] : List ℤ).length by decide)
    exact h
  have hb_step : ∀ n : ℕ, 4 ≤ n → P9445888636316524669.a n =
      P9445888636316524669.a (n - 1) + P9445888636316524669.a (n - 3) -
        P9445888636316524669.a (n - 4) := by
    intro n hn
    have hle : ([0, 2, 5, 6] : List ℤ).length ≤ n := by
      show 4 ≤ n
      exact hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
    dsimp only at h
    rw [if_pos (by omega : n - 1 < n), if_pos (by omega : n - 3 < n),
      if_pos (by omega : n - 4 < n)] at h
    simpa only [P9445888636316524669.a] using h
  have hf_period : ∀ n : ℕ, 4 ≤ n →
      P7382187908337048812.f1 n = P7382187908337048812.f1 (n - 3) := by
    intro n hn
    rw [hf_eq n (by omega), hf_eq (n - 3) (by omega)]
    have hmod : (n - 3) % 3 = n % 3 := by omega
    rw [hmod]
  have key : ∀ n : ℕ, (P7382187908337048812.a n : ℤ) =
      P9445888636316524669.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;>
          simp [ha_eq, Finset.sum_range_succ, hf0, hf_1, hf_2, hf_3,
            hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have ha_n : P7382187908337048812.a n =
            P7382187908337048812.a (n - 1) + P7382187908337048812.f1 n := by
          have h := ha_succ (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have ha_n3 : P7382187908337048812.a (n - 3) =
            P7382187908337048812.a (n - 4) + P7382187908337048812.f1 (n - 3) := by
          have h := ha_succ (n - 4)
          rwa [show n - 4 + 1 = n - 3 by omega] at h
        have hfper : P7382187908337048812.f1 n =
            P7382187908337048812.f1 (n - 3) := hf_period n hn4
        rw [hb_step n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega),
          ← ih (n - 4) (by omega)]
        omega
  rw [key n]
  simp only [A047267, Nat.add_sub_cancel]
