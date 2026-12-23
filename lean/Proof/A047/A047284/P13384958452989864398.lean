import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3/(4-a(n-3))]` with `a(0)=2, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047284.P13384958452989864398.correct : A047284.P13384958452989864398.Spec := by
  intro n
  have hf0 : P13384958452989864398.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 0) (by norm_num)
    simpa [P13384958452989864398.f1] using h
  have hf1 : P13384958452989864398.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 1) (by norm_num)
    simpa [P13384958452989864398.f1] using h
  have hf2 : P13384958452989864398.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 2) (by norm_num)
    simpa [P13384958452989864398.f1] using h
  have hf3 : P13384958452989864398.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 3) (by norm_num)
    simpa [P13384958452989864398.f1] using h
  have hb0 : P9390719853575627462.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P9390719853575627462.a] using h
  have hb1 : P9390719853575627462.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P9390719853575627462.a] using h
  have hb2 : P9390719853575627462.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P9390719853575627462.a] using h
  have hb3 : P9390719853575627462.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P9390719853575627462.a] using h
  have hf_rec : ∀ n, 4 ≤ n → P13384958452989864398.f1 n =
      3 / (4 - P13384958452989864398.f1 (n - 3)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := n) (by simpa using hn)
    have h3 : n - 3 < n := by omega
    simpa [P13384958452989864398.f1, h3] using h
  have hb_rec : ∀ n, 4 ≤ n → P9390719853575627462.a n =
      P9390719853575627462.a (n - 1) + P9390719853575627462.a (n - 3) -
        P9390719853575627462.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 3, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [P9390719853575627462.a, h1, h3, h4] using h
  have hf13 : ∀ n, 1 ≤ n → P13384958452989864398.f1 n = 1 ∨
      P13384958452989864398.f1 n = 3 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih hn
    by_cases hlt : n < 4
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · left
        exact hf1
      · right
        exact hf2
      · right
        exact hf3
    · have hge : 4 ≤ n := by omega
      have hih := ih (n - 3) (by omega) (by omega)
      have hper : P13384958452989864398.f1 n =
          P13384958452989864398.f1 (n - 3) := by
        rw [hf_rec n hge]
        rcases hih with h | h
        · rw [h]
          norm_num
        · rw [h]
          norm_num
      rcases hih with h | h
      · left
        rw [hper, h]
      · right
        rw [hper, h]
  have hf_period : ∀ n, 4 ≤ n → P13384958452989864398.f1 n =
      P13384958452989864398.f1 (n - 3) := by
    intro n hn
    rw [hf_rec n hn]
    rcases hf13 (n - 3) (by omega) with h | h <;> rw [h] <;> norm_num
  have hf_diff : ∀ n, 1 ≤ n → P13384958452989864398.f1 n =
      (P9390719853575627462.a n : ℚ) - (P9390719853575627462.a (n - 1) : ℚ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih hn
    by_cases hlt : n < 4
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · norm_num [hf1, hb1, hb0]
      · norm_num [hf2, hb2, hb1]
      · norm_num [hf3, hb3, hb2]
    · have hge : 4 ≤ n := by omega
      have hih := ih (n - 3) (by omega) (by omega)
      have e : n - 3 - 1 = n - 4 := by omega
      rw [e] at hih
      have hbq : (P9390719853575627462.a n : ℚ) =
          (P9390719853575627462.a (n - 1) : ℚ) +
            (P9390719853575627462.a (n - 3) : ℚ) -
            (P9390719853575627462.a (n - 4) : ℚ) := by
        exact_mod_cast hb_rec n hge
      rw [hf_period n hge, hih, hbq]
      ring
  have hsum : ∀ n, ∑ j ∈ Finset.range (n + 1), P13384958452989864398.f1 j =
      (P9390719853575627462.a n : ℚ) := by
    intro n
    induction n with
    | zero =>
      simp [Finset.sum_range_succ, hf0, hb0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf_diff (k + 1) (by omega)]
      have ek : k + 1 - 1 = k := by omega
      rw [ek]
      ring
  have h := hsum n
  simpa [P13384958452989864398.a, A047284] using h
