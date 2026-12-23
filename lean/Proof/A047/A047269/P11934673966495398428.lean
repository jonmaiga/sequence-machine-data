import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=1` -/
theorem A047269.P11934673966495398428.correct : A047269.P11934673966495398428.Spec := by
  have hf0 : P11934673966495398428.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1] (fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    simpa [P11934673966495398428.f1] using h
  have hf1 : P11934673966495398428.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1] (fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    simpa [P11934673966495398428.f1] using h
  have hf2 : P11934673966495398428.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1] (fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    simpa [P11934673966495398428.f1] using h
  have hf3 : P11934673966495398428.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1] (fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    simpa [P11934673966495398428.f1] using h
  have hf4 : P11934673966495398428.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1] (fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    simpa [P11934673966495398428.f1] using h
  have hfstep4 : ∀ m, 1 ≤ m → P11934673966495398428.f1 (m + 4) = P11934673966495398428.f1 m := by
    intro m hm
    have hlen : ([0, 1, 1, 3, 1] : List ℕ).length ≤ m + 4 := by
      show 5 ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 3, 1] (fun n f1 => f1 (n - 4)) (n := m + 4) hlen
    simpa [P11934673966495398428.f1, show m < m + 4 by omega, show m + 4 - 4 = m by omega] using h
  have hblock : ∀ m, P11934673966495398428.f1 (m + 1) + P11934673966495398428.f1 (m + 2) + P11934673966495398428.f1 (m + 3) + P11934673966495398428.f1 (m + 4) = 6 := by
    intro m
    induction m with
    | zero =>
      show P11934673966495398428.f1 1 + P11934673966495398428.f1 2 + P11934673966495398428.f1 3 + P11934673966495398428.f1 4 = 6
      rw [hf1, hf2, hf3, hf4]
    | succ k ih =>
      show P11934673966495398428.f1 (k + 2) + P11934673966495398428.f1 (k + 3) + P11934673966495398428.f1 (k + 4) + P11934673966495398428.f1 (k + 5) = 6
      have hper : P11934673966495398428.f1 (k + 5) = P11934673966495398428.f1 (k + 1) := hfstep4 (k + 1) (by omega)
      omega
  have ha_def : ∀ n, P11934673966495398428.a n = ∑ j ∈ Finset.range (n + 1), P11934673966495398428.f1 j := by
    intro n
    rfl
  have hstep_a1 : ∀ k, P11934673966495398428.a (k + 1) = P11934673966495398428.a k + P11934673966495398428.f1 (k + 1) := by
    intro k
    rw [ha_def (k + 1), ha_def k, Finset.sum_range_succ]
  have ha0 : P11934673966495398428.a 0 = 0 := by
    rw [ha_def 0]
    simp [hf0]
  have ha1 : P11934673966495398428.a 1 = 1 := by
    simpa [ha0, hf1] using hstep_a1 0
  have ha2 : P11934673966495398428.a 2 = 2 := by
    simpa [ha1, hf2] using hstep_a1 1
  have ha3 : P11934673966495398428.a 3 = 5 := by
    simpa [ha2, hf3] using hstep_a1 2
  have ha_add4 : ∀ m, P11934673966495398428.a (m + 4) = P11934673966495398428.a m + 6 := by
    intro m
    have e1 : P11934673966495398428.a (m + 1) = P11934673966495398428.a m + P11934673966495398428.f1 (m + 1) := hstep_a1 m
    have e2 : P11934673966495398428.a (m + 2) = P11934673966495398428.a (m + 1) + P11934673966495398428.f1 (m + 2) := hstep_a1 (m + 1)
    have e3 : P11934673966495398428.a (m + 3) = P11934673966495398428.a (m + 2) + P11934673966495398428.f1 (m + 3) := hstep_a1 (m + 2)
    have e4 : P11934673966495398428.a (m + 4) = P11934673966495398428.a (m + 3) + P11934673966495398428.f1 (m + 4) := hstep_a1 (m + 3)
    have hb := hblock m
    omega
  have hmain_aux : ∀ N n, n ≤ N → (P11934673966495398428.a n : ℤ) = (n : ℤ) + 2 * ⌊((n : ℚ) + 1) / 4⌋ := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      rw [ha0]
      norm_num
    | succ N ihN =>
      intro n hn
      by_cases hn4n : n < 4
      · interval_cases n <;> simp only [ha0, ha1, ha2, ha3] <;> norm_num
      · push_neg at hn4n
        have hnm : n - 4 ≤ N := by omega
        have ih := ihN (n - 4) hnm
        have hstepn : P11934673966495398428.a n = P11934673966495398428.a (n - 4) + 6 := by
          have h := ha_add4 (n - 4)
          have e : n - 4 + 4 = n := by omega
          rw [e] at h
          exact h
        have hcastZ : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by
          rw [Nat.cast_sub hn4n]
          push_cast
          ring
        have hcastQ : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
          rw [Nat.cast_sub hn4n]
          push_cast
          ring
        have hfloor : ⌊((n : ℚ) + 1) / 4⌋ = ⌊(((n - 4 : ℕ) : ℚ) + 1) / 4⌋ + 1 := by
          have e : ((n : ℚ) + 1) / 4 = (((n - 4 : ℕ) : ℚ) + 1) / 4 + 1 := by
            rw [hcastQ]
            ring
          rw [e, Int.floor_add_one]
        have hcast_a : (P11934673966495398428.a n : ℤ) = (P11934673966495398428.a (n - 4) : ℤ) + 6 := by
          exact_mod_cast hstepn
        rw [hcast_a, ih, hfloor, hcastZ]
        ring
  intro n
  have h := hmain_aux n n (le_refl n)
  simp only [A047269, P17480727104788875.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact h
