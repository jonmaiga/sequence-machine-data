import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[6-a(n-1)*a(n-2)]` with `a(0)=4, a(1)=1, a(2)=1` -/
theorem A047311.P5975689727271636749.correct : A047311.P5975689727271636749.Spec := by
  intro n
  have hf0 : P5975689727271636749.f1 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P5975689727271636749.f1] using h
  have hf1 : P5975689727271636749.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P5975689727271636749.f1] using h
  have hf2 : P5975689727271636749.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P5975689727271636749.f1] using h
  have hf_step : ∀ n, 3 ≤ n →
      P5975689727271636749.f1 n =
        6 - P5975689727271636749.f1 (n - 1) * P5975689727271636749.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([4, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := n) (by exact hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [P5975689727271636749.f1, h1, h2] using h
  have hf3 : P5975689727271636749.f1 3 = 5 := by
    have h := hf_step 3 (by norm_num)
    have e1 : (3 : ℕ) - 1 = 2 := rfl
    have e2 : (3 : ℕ) - 2 = 1 := rfl
    rw [e1, e2, hf2, hf1] at h
    norm_num at h
    exact h
  have hf4 : P5975689727271636749.f1 4 = 1 := by
    have h := hf_step 4 (by norm_num)
    have e1 : (4 : ℕ) - 1 = 3 := rfl
    have e2 : (4 : ℕ) - 2 = 2 := rfl
    rw [e1, e2, hf3, hf2] at h
    norm_num at h
    exact h
  have hf5 : P5975689727271636749.f1 5 = 1 := by
    have h := hf_step 5 (by norm_num)
    have e1 : (5 : ℕ) - 1 = 4 := rfl
    have e2 : (5 : ℕ) - 2 = 3 := rfl
    rw [e1, e2, hf4, hf3] at h
    norm_num at h
    exact h
  have hf_period : ∀ n, 4 ≤ n →
      P5975689727271636749.f1 n = P5975689727271636749.f1 (n - 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h6 : n < 6
      · interval_cases n
        · norm_num [hf4, hf1]
        · norm_num [hf5, hf2]
      · have h1 : P5975689727271636749.f1 (n - 1) = P5975689727271636749.f1 (n - 4) := by
          have hi := ih (n - 1) (by omega) (by omega)
          have e : n - 1 - 3 = n - 4 := by omega
          rwa [e] at hi
        have h2 : P5975689727271636749.f1 (n - 2) = P5975689727271636749.f1 (n - 5) := by
          have hi := ih (n - 2) (by omega) (by omega)
          have e : n - 2 - 3 = n - 5 := by omega
          rwa [e] at hi
        have hstepn := hf_step n (by omega)
        have hstep3 : P5975689727271636749.f1 (n - 3) =
            6 - P5975689727271636749.f1 (n - 4) * P5975689727271636749.f1 (n - 5) := by
          have h := hf_step (n - 3) (by omega)
          have e1 : n - 3 - 1 = n - 4 := by omega
          have e2 : n - 3 - 2 = n - 5 := by omega
          rwa [e1, e2] at h
        rw [hstepn, hstep3, h1, h2]
  have hb0 : A047311.P14346593823484831739.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hb1 : A047311.P14346593823484831739.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hb2 : A047311.P14346593823484831739.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hb3 : A047311.P14346593823484831739.a 3 = 11 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hb_step : ∀ n, 4 ≤ n →
      A047311.P14346593823484831739.a n =
        A047311.P14346593823484831739.a (n - 1) +
          A047311.P14346593823484831739.a (n - 3) -
          A047311.P14346593823484831739.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by exact hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    simpa [A047311.P14346593823484831739.a, h1, h2, h3] using h
  have ha_step : ∀ m, P5975689727271636749.a (m + 1) =
      P5975689727271636749.a m + P5975689727271636749.f1 (m + 1) := by
    intro m
    simp only [P5975689727271636749.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have ha0 : P5975689727271636749.a 0 = 4 := by
    simp [P5975689727271636749.a, hf0]
  have ha1 : P5975689727271636749.a 1 = 5 := by
    have h := ha_step 0
    norm_num [ha0, hf1] at h
    exact h
  have ha2 : P5975689727271636749.a 2 = 6 := by
    have h := ha_step 1
    norm_num [ha1, hf2] at h
    exact h
  have ha3 : P5975689727271636749.a 3 = 11 := by
    have h := ha_step 2
    norm_num [ha2, hf3] at h
    exact h
  have ha_eq : ∀ n, P5975689727271636749.a n =
      A047311.P14346593823484831739.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn4 : n < 4
      · interval_cases n
        · rw [ha0, hb0]
        · rw [ha1, hb1]
        · rw [ha2, hb2]
        · rw [ha3, hb3]
      · have hn : 4 ≤ n := by omega
        have ha_n : P5975689727271636749.a n =
            P5975689727271636749.a (n - 1) + P5975689727271636749.f1 n := by
          have h := ha_step (n - 1)
          have e : n - 1 + 1 = n := by omega
          rwa [e] at h
        have ha_n3 : P5975689727271636749.a (n - 3) =
            P5975689727271636749.a (n - 4) + P5975689727271636749.f1 (n - 3) := by
          have h := ha_step (n - 4)
          have e : n - 4 + 1 = n - 3 := by omega
          rwa [e] at h
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hb := hb_step n hn
        have hper := hf_period n hn
        rw [ha_n, hb, ih1, hper]
        have hdiff : A047311.P14346593823484831739.a (n - 3) =
            A047311.P14346593823484831739.a (n - 4) +
              P5975689727271636749.f1 (n - 3) := by
          rw [← ih3, ← ih4]
          exact ha_n3
        rw [hdiff]
        ring
  simpa [A047311] using ha_eq n
