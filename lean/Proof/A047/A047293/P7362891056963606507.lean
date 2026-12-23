import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)!]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=2` -/
theorem A047293.P7362891056963606507.correct : A047293.P7362891056963606507.Spec := by
  have h0 : P7362891056963606507.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 0) (by simp)
    simp at h
    exact h
  have h1 : P7362891056963606507.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 1) (by simp)
    simp at h
    exact h
  have h2 : P7362891056963606507.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 2) (by simp)
    simp at h
    exact h
  have h3 : P7362891056963606507.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 3) (by simp)
    simp at h
    exact h
  have hstep : ∀ k, P7362891056963606507.f1 (k + 4) = Nat.factorial (P7362891056963606507.f1 k) := by
    intro k
    have h := SequenceMachineLib.rec_of_le ([0, 2, 2, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 4))) (n := k + 4) (by simp)
    simp at h
    exact h
  have hf : ∀ n, P7362891056963606507.f1 n = if n = 0 then 0 else if n % 4 = 0 then 1 else 2 := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp [h0, h1, h2, h3]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have ihk := ih k (by omega)
      rw [hstep k, ihk]
      by_cases hk0 : k = 0
      · subst hk0
        norm_num [Nat.factorial]
      · by_cases hkm : k % 4 = 0
        · have e1 : k + 4 ≠ 0 := by omega
          have e2 : (k + 4) % 4 = 0 := by omega
          simp [hk0, hkm, e1, e2]
        · have e1 : k + 4 ≠ 0 := by omega
          have e2 : (k + 4) % 4 ≠ 0 := by omega
          simp [hk0, hkm, e1, e2, Nat.factorial]
  have hper : ∀ m, m ≠ 0 → P7362891056963606507.f1 (m + 4) = P7362891056963606507.f1 m := by
    intro m hm
    rw [hstep m, hf m, if_neg hm]
    split_ifs <;> norm_num [Nat.factorial]
  have h4 : P7362891056963606507.f1 4 = 1 := by
    have h := hstep 0
    simp [h0] at h
    exact h
  have hwin : ∀ n, P7362891056963606507.f1 (n + 1) + P7362891056963606507.f1 (n + 2) + P7362891056963606507.f1 (n + 3) + P7362891056963606507.f1 (n + 4) = 7 := by
    intro n
    induction n with
    | zero => norm_num [h1, h2, h3, h4]
    | succ n ih =>
        show P7362891056963606507.f1 (n + 2) + P7362891056963606507.f1 (n + 3) + P7362891056963606507.f1 (n + 4) + P7362891056963606507.f1 (n + 5) = 7
        have hp : P7362891056963606507.f1 (n + 5) = P7362891056963606507.f1 (n + 1) := hper (n + 1) (by omega)
        rw [hp]
        omega
  have ha_step : ∀ n, P7362891056963606507.a (n + 4) = P7362891056963606507.a n + 7 := by
    intro n
    have hw := hwin n
    simp only [P7362891056963606507.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    omega
  have hB_step : ∀ k, A047293 (k + 4 + 1) = A047293 (k + 1) + 7 := by
    intro k
    simp only [A047293, A047293.P14738419033984554259.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have e1 : (7 * ((k + 4 : ℕ) : ℚ) + 2) / 2 = (7 * (k : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ) := by
      push_cast
      ring
    have hc : ⌈(7 * (k : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ)⌉ = ⌈(7 * (k : ℚ) + 2) / 2⌉ + 14 := by
      apply le_antisymm
      · rw [Int.ceil_le]
        have hle := Int.le_ceil ((7 * (k : ℚ) + 2) / 2)
        push_cast
        push_cast at hle
        linarith
      · have hlt : (⌈(7 * (k : ℚ) + 2) / 2⌉ + 13 : ℤ) < ⌈(7 * (k : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ)⌉ := by
          have hq : (((⌈(7 * (k : ℚ) + 2) / 2⌉ + 13 : ℤ) : ℚ)) < ((⌈(7 * (k : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ)⌉ : ℤ) : ℚ) := by
            have hh1 := Int.ceil_lt_add_one ((7 * (k : ℚ) + 2) / 2)
            have hh2 := Int.le_ceil ((7 * (k : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ))
            push_cast
            push_cast at hh1 hh2
            linarith
          exact_mod_cast hq
        omega
    have e2 : ∀ c : ℤ, (((c + 14 : ℤ) : ℚ) / 2) = (c : ℚ) / 2 + ((7 : ℤ) : ℚ) := by
      intro c
      push_cast
      ring
    rw [e1, hc, e2]
    simp
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hn : n < 4
  · interval_cases n <;> simp only [P7362891056963606507.a, SequenceMachineLib.memo_apply, A047293, A047293.P14738419033984554259.a] <;> norm_num [Finset.sum_range_succ, h0, h1, h2, h3]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have ihk := ih k (by omega)
    rw [ha_step k, hB_step k]
    push_cast
    rw [ihk]
