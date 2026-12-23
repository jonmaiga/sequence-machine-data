import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-4))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1, a(4)=2` -/
theorem A047379.P13228013830479024175.correct : A047379.P13228013830479024175.Spec := by
  have hf0 : P13228013830479024175.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    simpa [P13228013830479024175.f1] using h
  have hf1 : P13228013830479024175.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    simpa [P13228013830479024175.f1] using h
  have hf2 : P13228013830479024175.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    simpa [P13228013830479024175.f1] using h
  have hf3 : P13228013830479024175.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    simpa [P13228013830479024175.f1] using h
  have hf4 : P13228013830479024175.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 2, 2, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    simpa [P13228013830479024175.f1] using h
  have hf_step : ∀ n, 5 ≤ n → P13228013830479024175.f1 n = P13228013830479024175.f1 (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 2, 2, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := n) (by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [P13228013830479024175.f1, hlt] using h
  have hf_formula : ∀ n, 1 ≤ n → P13228013830479024175.f1 n = if n % 4 = 3 then 1 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hn5 : n < 5
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hmod : (n - 4) % 4 = n % 4 := by omega
        rw [hf_step n (by omega), ih (n - 4) (by omega) (by omega), hmod]
  have ha_step : ∀ n, 1 ≤ n → P13228013830479024175.a n = P13228013830479024175.a (n - 1) + P13228013830479024175.f1 n := by
    intro n hn
    have e1 : (n - 1) + 1 = n := by omega
    simp only [P13228013830479024175.a, SequenceMachineLib.memo_apply]
    rw [e1, Finset.sum_range_succ]
  have ha4 : ∀ n, 4 ≤ n → P13228013830479024175.a n = P13228013830479024175.a (n - 4) + 7 := by
    intro n hn
    have h1 := ha_step n (by omega)
    have h2 := ha_step (n - 1) (by omega)
    have h3 := ha_step (n - 2) (by omega)
    have h4 := ha_step (n - 3) (by omega)
    rw [show (n - 1) - 1 = n - 2 by omega] at h2
    rw [show (n - 2) - 1 = n - 3 by omega] at h3
    rw [show (n - 3) - 1 = n - 4 by omega] at h4
    have hsum : P13228013830479024175.f1 (n - 3) + P13228013830479024175.f1 (n - 2) + P13228013830479024175.f1 (n - 1) + P13228013830479024175.f1 n = 7 := by
      have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rw [hf_formula (n - 3) (by omega), hf_formula (n - 2) (by omega), hf_formula (n - 1) (by omega), hf_formula n (by omega)]
      rcases hmod4 with h | h | h | h <;> split_ifs <;> omega
    omega
  have hmain : ∀ n, (P13228013830479024175.a n : ℤ) = A047379 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [P13228013830479024175.a, A047379, A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3] <;> norm_num [Int.floor_eq_iff]
      · have hn4 : 4 ≤ n := by omega
        have hih := ih (n - 4) (by omega)
        have ha_cast : (P13228013830479024175.a n : ℤ) = (P13228013830479024175.a (n - 4) : ℤ) + 7 := by
          rw [ha4 n hn4]
          push_cast
          ring
        rw [ha_cast, hih]
        have hfloor : A047379 (n + 1) = A047379 ((n - 4) + 1) + 7 := by
          have e1 : (n + 1) - 1 = n := by omega
          have e2 : ((n - 4) + 1) - 1 = n - 4 := by omega
          have hc : (((n - 4 : ℕ) : ℤ)) = (n : ℤ) - 4 := by simp [Nat.cast_sub hn4]
          have harg : (7 * ((n : ℚ) + 1) - 5) / 4 = (7 * (((n : ℚ) - 4) + 1) - 5) / 4 + ((7 : ℤ) : ℚ) := by
            push_cast
            ring
          simp only [A047379, e1, e2, A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply]
          rw [hc]
          push_cast
          rw [harg, Int.floor_add_intCast]
        exact hfloor.symm
  exact hmain
