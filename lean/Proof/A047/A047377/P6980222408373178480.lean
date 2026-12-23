import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1, a(4)=2` -/
theorem A047377.P6980222408373178480.correct : A047377.P6980222408373178480.Spec := by
  have hf0 : P6980222408373178480.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 3, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    simpa [P6980222408373178480.f1] using h
  have hf1 : P6980222408373178480.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 3, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    simpa [P6980222408373178480.f1] using h
  have hf2 : P6980222408373178480.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 3, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    simpa [P6980222408373178480.f1] using h
  have hf3 : P6980222408373178480.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 3, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    simpa [P6980222408373178480.f1] using h
  have hf4 : P6980222408373178480.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 1, 3, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    simpa [P6980222408373178480.f1] using h
  have hf_step : ∀ n, 5 ≤ n → P6980222408373178480.f1 n = P6980222408373178480.f1 (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 1, 3, 1, 2]) (step := fun n f1 => f1 (n - 4)) (n := n) (by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [P6980222408373178480.f1, hlt] using h
  have hf5 : P6980222408373178480.f1 5 = 1 := by
    have h := hf_step 5 (by omega)
    simpa [hf1] using h
  have hf6 : P6980222408373178480.f1 6 = 3 := by
    have h := hf_step 6 (by omega)
    simpa [hf2] using h
  have hf7 : P6980222408373178480.f1 7 = 1 := by
    have h := hf_step 7 (by omega)
    simpa [hf3] using h
  have hsum4 : ∀ m, P6980222408373178480.f1 (m + 1) + P6980222408373178480.f1 (m + 2) + P6980222408373178480.f1 (m + 3) + P6980222408373178480.f1 (m + 4) = 7 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [hf1, hf2, hf3, hf4, hf5, hf6, hf7]
      · have ih' := ih (m - 4) (by omega)
        rw [show m - 4 + 1 = m - 3 by omega, show m - 4 + 2 = m - 2 by omega, show m - 4 + 3 = m - 1 by omega, show m - 4 + 4 = m by omega] at ih'
        have t1 : P6980222408373178480.f1 (m + 1) = P6980222408373178480.f1 (m - 3) := by
          have h := hf_step (m + 1) (by omega)
          rwa [show m + 1 - 4 = m - 3 by omega] at h
        have t2 : P6980222408373178480.f1 (m + 2) = P6980222408373178480.f1 (m - 2) := by
          have h := hf_step (m + 2) (by omega)
          rwa [show m + 2 - 4 = m - 2 by omega] at h
        have t3 : P6980222408373178480.f1 (m + 3) = P6980222408373178480.f1 (m - 1) := by
          have h := hf_step (m + 3) (by omega)
          rwa [show m + 3 - 4 = m - 1 by omega] at h
        have t4 : P6980222408373178480.f1 (m + 4) = P6980222408373178480.f1 m := by
          have h := hf_step (m + 4) (by omega)
          rwa [show m + 4 - 4 = m by omega] at h
        rw [t1, t2, t3, t4]
        exact ih'
  have hmain : ∀ n, (P6980222408373178480.a n : ℤ) = A047377 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [P6980222408373178480.a, A047377, P13747638712742402340.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hih := ih m (by omega)
        have h7 := hsum4 m
        have ha : P6980222408373178480.a (m + 4) = P6980222408373178480.a m + (P6980222408373178480.f1 (m + 1) + P6980222408373178480.f1 (m + 2) + P6980222408373178480.f1 (m + 3) + P6980222408373178480.f1 (m + 4)) := by
          simp only [P6980222408373178480.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
          ring
        have haZ : (P6980222408373178480.a (m + 4) : ℤ) = (P6980222408373178480.a m : ℤ) + 7 := by omega
        have hR : A047377 (m + 4 + 1) = A047377 (m + 1) + 7 := by
          simp only [A047377, P13747638712742402340.a, SequenceMachineLib.memo_apply]
          rw [show m + 4 + 1 - 1 = m + 4 by omega, show m + 1 - 1 = m by omega]
          have e2 : (((m + 4 : ℕ) : ℚ) / 2) = ((m : ℚ) / 2) + ((2 : ℤ) : ℚ) := by
            push_cast
            ring
          have e4 : ((((m + 4 : ℕ) : ℤ) - 2 : ℚ) / 4) = (((m : ℤ) - 2 : ℚ) / 4) + ((1 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [e2, e4, Int.floor_add_intCast, Int.floor_add_intCast]
          push_cast
          ring
        rw [haZ, hih, hR]
  exact hmain
