import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3-C(2, dr(∑[n]))]` -/
theorem A047284.P6222709844404354681.correct : A047284.P6222709844404354681.Spec := by
  intro n
  have hf2 : ∀ j, P6222709844404354681.f2 j = j := by
    intro j
    simp only [P6222709844404354681.f2, SequenceMachineLib.memo_apply]
  have hT2 : ∀ m, 2 * (∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp [hf2]
    | succ k ih =>
      rw [Finset.sum_range_succ, hf2 (k + 1)]
      linear_combination ih
  have hf1_eq : ∀ m, 0 < (∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) →
      P6222709844404354681.f1 m = 3 - (Nat.choose 2 (1 + ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) - 1) % 9) : ℤ) := by
    intro m hpos
    have hne : ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hpos)
    have hdr : SequenceMachineLib.digitalRoot ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j : ℕ) : ℤ) =
        1 + ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) - 1) % 9 := by
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne]
      simp only [Int.natAbs_natCast]
    simp only [P6222709844404354681.f1, SequenceMachineLib.memo_apply]
    rw [hdr]
  have hf1_of_mod1 : ∀ m, (∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) % 9 = 1 →
      P6222709844404354681.f1 m = 1 := by
    intro m hmmod
    have hpos : 0 < (∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) := by omega
    rw [hf1_eq m hpos, show ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) - 1) % 9 = 0 by omega]
    decide
  have hf1_of_dvd3 : ∀ m, 0 < (∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) →
      3 ∣ (∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) →
      P6222709844404354681.f1 m = 3 := by
    intro m hpos hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hcases : ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) - 1) % 9 = 8 ∨
        ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) - 1) % 9 = 2 ∨
        ((∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) - 1) % 9 = 5 := by omega
    rw [hf1_eq m hpos]
    rcases hcases with h | h | h <;> rw [h] <;> decide
  have hf1_val : ∀ m, 1 ≤ m → P6222709844404354681.f1 m = if m % 3 = 1 then 1 else 3 := by
    intro m hm
    have hpos : 0 < (∑ j ∈ Finset.range (m + 1), P6222709844404354681.f2 j) := by
      have h2 := hT2 m
      have hp : 0 < m * (m + 1) := Nat.mul_pos hm (by omega)
      omega
    by_cases hmod : m % 3 = 1
    · rw [if_pos hmod]
      obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      have h2m := hT2 (3 * k + 1)
      have h2k := hT2 k
      have hSeq : 2 * (∑ j ∈ Finset.range (3 * k + 1 + 1), P6222709844404354681.f2 j) =
          18 * (∑ j ∈ Finset.range (k + 1), P6222709844404354681.f2 j) + 2 := by
        linear_combination h2m - 9 * h2k
      exact hf1_of_mod1 _ (by omega)
    · rw [if_neg hmod]
      have hm3 : m % 3 = 0 ∨ m % 3 = 2 := by omega
      rcases hm3 with hm3 | hm3
      · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
        have hSeq : 2 * (∑ j ∈ Finset.range (3 * k + 1), P6222709844404354681.f2 j) =
            3 * (k * (3 * k + 1)) := by
          have h2 := hT2 (3 * k)
          linear_combination h2
        exact hf1_of_dvd3 _ hpos (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
        have hSeq : 2 * (∑ j ∈ Finset.range (3 * k + 2 + 1), P6222709844404354681.f2 j) =
            3 * ((3 * k + 2) * (k + 1)) := by
          have h2 := hT2 (3 * k + 2)
          linear_combination h2
        exact hf1_of_dvd3 _ hpos (by omega)
  have hf1_period : ∀ m, 1 ≤ m → P6222709844404354681.f1 (m + 3) = P6222709844404354681.f1 m := by
    intro m hm
    rw [hf1_val (m + 3) (by omega), hf1_val m hm]
    have hmod : (m + 3) % 3 = m % 3 := by omega
    rw [hmod]
  have ha_step : ∀ m, P6222709844404354681.a (m + 1) =
      P6222709844404354681.a m + P6222709844404354681.f1 (m + 1) := by
    intro m
    simp only [P6222709844404354681.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hBstep : ∀ m, P9390719853575627462.a (m + 4) =
      P9390719853575627462.a (m + 3) + P9390719853575627462.a (m + 1) - P9390719853575627462.a m := by
    intro m
    have hle : ([2, 3, 6, 9] : List ℤ).length ≤ m + 4 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h := SequenceMachineLib.rec_of_le ([2, 3, 6, 9] : List ℤ)
      (fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := m + 4) hle
    simp only [P9390719853575627462.a]
    rw [h]
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega]
    rw [if_pos (show m + 3 < m + 4 by omega), if_pos (show m + 1 < m + 4 by omega),
      if_pos (show m < m + 4 by omega)]
  have hf10 : P6222709844404354681.f1 0 = 2 := by
    simp only [P6222709844404354681.f1, P6222709844404354681.f2,
      SequenceMachineLib.memo_apply, Finset.sum_range_one]
    norm_num [SequenceMachineLib.digitalRoot]
  have hf11 : P6222709844404354681.f1 1 = 1 := by
    simp [hf1_val 1 (show 1 ≤ 1 by norm_num)]
  have hf12 : P6222709844404354681.f1 2 = 3 := by
    simp [hf1_val 2 (show 1 ≤ 2 by norm_num)]
  have hf13 : P6222709844404354681.f1 3 = 3 := by
    simp [hf1_val 3 (show 1 ≤ 3 by norm_num)]
  have ha0 : P6222709844404354681.a 0 = 2 := by
    simp only [P6222709844404354681.a, SequenceMachineLib.memo_apply, Finset.sum_range_one]
    exact hf10
  have ha1 : P6222709844404354681.a 1 = 3 := by
    have h : P6222709844404354681.a 1 = P6222709844404354681.a 0 + P6222709844404354681.f1 1 := ha_step 0
    norm_num [h, ha0, hf11]
  have ha2 : P6222709844404354681.a 2 = 6 := by
    have h : P6222709844404354681.a 2 = P6222709844404354681.a 1 + P6222709844404354681.f1 2 := ha_step 1
    norm_num [h, ha1, hf12]
  have ha3 : P6222709844404354681.a 3 = 9 := by
    have h : P6222709844404354681.a 3 = P6222709844404354681.a 2 + P6222709844404354681.f1 3 := ha_step 2
    norm_num [h, ha2, hf13]
  have hB0 : P9390719853575627462.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 0) (by decide)
    simpa [P9390719853575627462.a] using h
  have hB1 : P9390719853575627462.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 1) (by decide)
    simpa [P9390719853575627462.a] using h
  have hB2 : P9390719853575627462.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 2) (by decide)
    simpa [P9390719853575627462.a] using h
  have hB3 : P9390719853575627462.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 3) (by decide)
    simpa [P9390719853575627462.a] using h
  have key4 : ∀ n, P6222709844404354681.a n = P9390719853575627462.a n ∧
      P6222709844404354681.a (n + 1) = P9390719853575627462.a (n + 1) ∧
      P6222709844404354681.a (n + 2) = P9390719853575627462.a (n + 2) ∧
      P6222709844404354681.a (n + 3) = P9390719853575627462.a (n + 3) := by
    intro n
    induction n with
    | zero =>
      show P6222709844404354681.a 0 = P9390719853575627462.a 0 ∧
        P6222709844404354681.a 1 = P9390719853575627462.a 1 ∧
        P6222709844404354681.a 2 = P9390719853575627462.a 2 ∧
        P6222709844404354681.a 3 = P9390719853575627462.a 3
      exact ⟨by rw [ha0, hB0], by rw [ha1, hB1], by rw [ha2, hB2], by rw [ha3, hB3]⟩
    | succ k ih =>
      obtain ⟨hk0, hk1, hk2, hk3⟩ := ih
      refine ⟨hk1, hk2, hk3, ?_⟩
      show P6222709844404354681.a (k + 4) = P9390719853575627462.a (k + 4)
      have ha4 : P6222709844404354681.a (k + 4) =
          P6222709844404354681.a (k + 3) + P6222709844404354681.f1 (k + 4) := ha_step (k + 3)
      have ha1step : P6222709844404354681.a (k + 1) =
          P6222709844404354681.a k + P6222709844404354681.f1 (k + 1) := ha_step k
      have hper : P6222709844404354681.f1 (k + 4) = P6222709844404354681.f1 (k + 1) :=
        hf1_period (k + 1) (by omega)
      rw [ha4, hBstep k, ← hk3, ← hk1, ← hk0, ha1step, hper]
      ring
  have hk := (key4 n).1
  rw [hk]
  simp [A047284]
