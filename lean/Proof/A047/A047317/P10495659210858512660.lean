import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=1, a(5)=2` -/
theorem A047317.P10495659210858512660.correct : A047317.P10495659210858512660.Spec := by
  intro n
  have hF0 : P10495659210858512660.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P10495659210858512660.f1] using h
  have hF1 : P10495659210858512660.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P10495659210858512660.f1] using h
  have hF2 : P10495659210858512660.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P10495659210858512660.f1] using h
  have hF3 : P10495659210858512660.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P10495659210858512660.f1] using h
  have hF4 : P10495659210858512660.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P10495659210858512660.f1] using h
  have hF5 : P10495659210858512660.f1 5 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P10495659210858512660.f1] using h
  have hB0 : A047317.P6404990749782166978.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by norm_num)
    simpa [A047317.P6404990749782166978.a] using h
  have hB1 : A047317.P6404990749782166978.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by norm_num)
    simpa [A047317.P6404990749782166978.a] using h
  have hB2 : A047317.P6404990749782166978.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by norm_num)
    simpa [A047317.P6404990749782166978.a] using h
  have hB3 : A047317.P6404990749782166978.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by norm_num)
    simpa [A047317.P6404990749782166978.a] using h
  have hB4 : A047317.P6404990749782166978.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by norm_num)
    simpa [A047317.P6404990749782166978.a] using h
  have hB5 : A047317.P6404990749782166978.a 5 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by norm_num)
    simpa [A047317.P6404990749782166978.a] using h
  have hrecF : ∀ k, 6 ≤ k → P10495659210858512660.f1 k =
      P10495659210858512660.f1 (k - 5) ^ P10495659210858512660.f1 (k - 1) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([1, 1, 2, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := k) (by simpa using hk)
    have h1 : k - 5 < k := by omega
    have h2 : k - 1 < k := by omega
    simpa [P10495659210858512660.f1, h1, h2] using h
  have hrecB : ∀ k, 6 ≤ k → A047317.P6404990749782166978.a k =
      A047317.P6404990749782166978.a (k - 1) +
      A047317.P6404990749782166978.a (k - 5) -
      A047317.P6404990749782166978.a (k - 6) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([1, 2, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 5 < k := by omega
    have h3 : k - 6 < k := by omega
    simpa [A047317.P6404990749782166978.a, h1, h2, h3] using h
  have hf : ∀ k, P10495659210858512660.f1 k =
      if k = 0 then 1 else if k % 5 = 2 ∨ k % 5 = 0 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [hF0, hF1, hF2, hF3, hF4, hF5]
      · push_neg at hk
        have ih5 := ih (k - 5) (by omega)
        have ih1 := ih (k - 1) (by omega)
        have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by
          have hlt := Nat.mod_lt k (show 0 < 5 by norm_num)
          omega
        have hk0 : k ≠ 0 := by omega
        have h50 : k - 5 ≠ 0 := by omega
        have h10 : k - 1 ≠ 0 := by omega
        rw [hrecF k hk, ih5, ih1]
        rcases hr with r | r | r | r | r
        · have e5 : (k - 5) % 5 = 0 := by omega
          have e1 : (k - 1) % 5 = 4 := by omega
          norm_num [hk0, h50, h10, e5, e1, r]
        · have e5 : (k - 5) % 5 = 1 := by omega
          have e1 : (k - 1) % 5 = 0 := by omega
          norm_num [hk0, h50, h10, e5, e1, r]
        · have e5 : (k - 5) % 5 = 2 := by omega
          have e1 : (k - 1) % 5 = 1 := by omega
          norm_num [hk0, h50, h10, e5, e1, r]
        · have e5 : (k - 5) % 5 = 3 := by omega
          have e1 : (k - 1) % 5 = 2 := by omega
          norm_num [hk0, h50, h10, e5, e1, r]
        · have e5 : (k - 5) % 5 = 4 := by omega
          have e1 : (k - 1) % 5 = 3 := by omega
          norm_num [hk0, h50, h10, e5, e1, r]
  have hper : ∀ k, 6 ≤ k → P10495659210858512660.f1 k =
      P10495659210858512660.f1 (k - 5) := by
    intro k hk
    have e : (k - 5) % 5 = k % 5 := by omega
    have hk0 : k ≠ 0 := by omega
    have h50 : k - 5 ≠ 0 := by omega
    rw [hf k, hf (k - 5)]
    simp [hk0, h50, e]
  have key : ∀ k, (∑ j ∈ Finset.range (k + 1), (P10495659210858512660.f1 j : ℤ)) =
      A047317.P6404990749782166978.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;>
          norm_num [Finset.sum_range_succ, Finset.sum_range_zero,
            hF0, hF1, hF2, hF3, hF4, hF5, hB0, hB1, hB2, hB3, hB4, hB5]
      · push_neg at hk
        have ih1 := ih (k - 1) (by omega)
        have ih5 := ih (k - 5) (by omega)
        have ih6 := ih (k - 6) (by omega)
        rw [show (k - 1) + 1 = k by omega] at ih1
        rw [show (k - 6) + 1 = k - 5 by omega] at ih6
        have hb := hrecB k hk
        have hperZ : (P10495659210858512660.f1 k : ℤ) =
            (P10495659210858512660.f1 (k - 5) : ℤ) := by
          exact_mod_cast hper k hk
        have hsplit : (∑ j ∈ Finset.range (k + 1), (P10495659210858512660.f1 j : ℤ)) =
            (∑ j ∈ Finset.range k, (P10495659210858512660.f1 j : ℤ)) +
            (P10495659210858512660.f1 k : ℤ) :=
          Finset.sum_range_succ _ _
        have hsplit5 : (∑ j ∈ Finset.range ((k - 5) + 1), (P10495659210858512660.f1 j : ℤ)) =
            (∑ j ∈ Finset.range (k - 5), (P10495659210858512660.f1 j : ℤ)) +
            (P10495659210858512660.f1 (k - 5) : ℤ) :=
          Finset.sum_range_succ _ _
        linarith [hsplit, hsplit5, ih1, ih5, ih6, hb, hperZ]
  simp only [P10495659210858512660.a, SequenceMachineLib.memo_apply, A047317,
    Nat.add_sub_cancel, Nat.cast_sum]
  exact key n
