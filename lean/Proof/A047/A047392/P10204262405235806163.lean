import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2, a(4)=2` -/
theorem A047392.P10204262405235806163.correct : A047392.P10204262405235806163.Spec := by
  have hf0 : P10204262405235806163.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 2, 2]
      (fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    exact h
  have hf1 : P10204262405235806163.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 2, 2]
      (fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    exact h
  have hf2 : P10204262405235806163.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 2, 2]
      (fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    exact h
  have hf3 : P10204262405235806163.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 2, 2]
      (fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    exact h
  have hf4 : P10204262405235806163.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 2, 2]
      (fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    exact h
  have hf_rec : ∀ n, 5 ≤ n → P10204262405235806163.f1 n =
      P10204262405235806163.f1 (n - 4) := by
    intro n hn
    show SequenceMachineLib.rec [(0 : ℕ), 1, 2, 2, 2] (fun n f1 => f1 (n - 4)) n =
      SequenceMachineLib.rec [(0 : ℕ), 1, 2, 2, 2] (fun n f1 => f1 (n - 4)) (n - 4)
    have hlen : ([(0 : ℕ), 1, 2, 2, 2] : List ℕ).length ≤ n := by
      show 5 ≤ n
      omega
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show n - 4 < n by omega]
  have hf_form : ∀ n, 1 ≤ n → P10204262405235806163.f1 n =
      if n % 4 = 1 then 1 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hlt : n < 5
      · interval_cases n <;> simp [hf1, hf2, hf3, hf4]
      · have hstep : P10204262405235806163.f1 n =
            P10204262405235806163.f1 (n - 4) := hf_rec n (by omega)
        rw [hstep, ih (n - 4) (by omega) (by omega)]
        have hmod : (n - 4) % 4 = n % 4 := by omega
        rw [hmod]
  have hsum : ∀ n, (∑ j ∈ Finset.range (n + 1), P10204262405235806163.f1 j) =
      n + 3 * n / 4 := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf_form (n + 1) (by omega)]
      have hmodlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have hm1 : (n + 1) % 4 = 1 := by omega
        rw [if_pos hm1]
        omega
      · have hm1 : ¬ (n + 1) % 4 = 1 := by omega
        rw [if_neg hm1]
        omega
      · have hm1 : ¬ (n + 1) % 4 = 1 := by omega
        rw [if_neg hm1]
        omega
      · have hm1 : ¬ (n + 1) % 4 = 1 := by omega
        rw [if_neg hm1]
        omega
  intro n
  have ha : P10204262405235806163.a n =
      ∑ j ∈ Finset.range (n + 1), P10204262405235806163.f1 j := rfl
  have hR : A047392 (n + 1) = (n : ℤ) + ⌊(3 * (n : ℚ)) / 4⌋ := rfl
  have hfloor : ⌊(3 * (n : ℚ)) / 4⌋ = ((3 * n / 4 : ℕ) : ℤ) := by
    have h1 : 3 * n / 4 * 4 ≤ 3 * n := by omega
    have h2 : 3 * n < (3 * n / 4 + 1) * 4 := by omega
    have h1q : ((3 * n / 4 : ℕ) : ℚ) ≤ 3 * (n : ℚ) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast h1
    have h2q : 3 * (n : ℚ) / 4 < ((3 * n / 4 : ℕ) : ℚ) + 1 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast h2
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast
      exact h1q
    · push_cast
      exact h2q
  rw [ha, hsum n, hR, hfloor]
  push_cast
  ring
