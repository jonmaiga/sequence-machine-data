import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, a(n-3))]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3` -/
theorem A047244.P15144456198898848927.correct : A047244.P15144456198898848927.Spec := by
  unfold P15144456198898848927.Spec
  intro n
  have hf0 : P15144456198898848927.f1 0 = 0 := by
    simp [P15144456198898848927.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : P15144456198898848927.f1 1 = 2 := by
    simp [P15144456198898848927.f1, SequenceMachineLib.rec_of_lt]
  have hf2 : P15144456198898848927.f1 2 = 1 := by
    simp [P15144456198898848927.f1, SequenceMachineLib.rec_of_lt]
  have hf3 : P15144456198898848927.f1 3 = 3 := by
    simp [P15144456198898848927.f1, SequenceMachineLib.rec_of_lt]
  have hb0 : P6841592920032044211.a 0 = 0 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P6841592920032044211.a 1 = 2 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hb2 : P6841592920032044211.a 2 = 3 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hb3 : P6841592920032044211.a 3 = 6 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hf_step : ∀ k, 4 ≤ k →
      P15144456198898848927.f1 k = Nat.land 3 (P15144456198898848927.f1 (k - 3)) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [0, 2, 1, 3]
      (fun n f1 => Nat.land 3 (f1 (n - 3))) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P15144456198898848927.f1, hlt] using h
  have hb_step : ∀ k, 4 ≤ k →
      P6841592920032044211.a k =
        P6841592920032044211.a (k - 1) + P6841592920032044211.a (k - 3) -
          P6841592920032044211.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 3, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P6841592920032044211.a, h1, h3, h4] using h
  have hland : ∀ y : ℕ, y ≤ 3 → Nat.land 3 y = y := by
    intro y hy
    interval_cases y <;> decide
  have hf_bound : ∀ k, P15144456198898848927.f1 k ≤ 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hih := ih (k - 3) (by omega)
        rw [hf_step k hk4, hland _ hih]
        exact hih
  have hf_period : ∀ k, 4 ≤ k →
      P15144456198898848927.f1 k = P15144456198898848927.f1 (k - 3) := by
    intro k hk
    rw [hf_step k hk, hland _ (hf_bound (k - 3))]
  have hmain : ∀ k,
      (∑ j ∈ Finset.range (k + 1), (P15144456198898848927.f1 j : ℤ)) =
        P6841592920032044211.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;>
          norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
      · have hk4 : 4 ≤ k := by omega
        have ih1 := ih (k - 1) (by omega)
        have ih3 := ih (k - 3) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have hfk := hf_period k hk4
        have hsumk :
            (∑ j ∈ Finset.range (k + 1), (P15144456198898848927.f1 j : ℤ)) =
              (∑ j ∈ Finset.range ((k - 1) + 1), (P15144456198898848927.f1 j : ℤ)) +
                (P15144456198898848927.f1 k : ℤ) := by
          have e : k + 1 = (k - 1) + 1 + 1 := by omega
          rw [e, Finset.sum_range_succ, show (k - 1) + 1 = k by omega]
        have hsum3 :
            (∑ j ∈ Finset.range ((k - 3) + 1), (P15144456198898848927.f1 j : ℤ)) =
              (∑ j ∈ Finset.range ((k - 4) + 1), (P15144456198898848927.f1 j : ℤ)) +
                (P15144456198898848927.f1 (k - 3) : ℤ) := by
          have e : (k - 3) + 1 = (k - 4) + 1 + 1 := by omega
          rw [e, Finset.sum_range_succ, show (k - 4) + 1 = k - 3 by omega]
        rw [hb_step k hk4, ← ih1, ← ih3, ← ih4, hsumk, hsum3, hfk]
        ring
  have ha_nat : P15144456198898848927.a n =
      ∑ j ∈ Finset.range (n + 1), P15144456198898848927.f1 j := by
    simp [P15144456198898848927.a]
  rw [ha_nat]
  push_cast
  simpa [A047244] using hmain n
