import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^(a(n-1)%4)]` with `a(0)=0` -/
theorem A047357.P8563649250708330009.correct : A047357.P8563649250708330009.Spec := by
  intro n
  have hf0 : P8563649250708330009.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℕ)
      (fun n f1 => 2 ^ (f1 (n - 1) % 4)) (n := 0) (by norm_num)
    simpa [P8563649250708330009.f1] using h
  have hf_succ : ∀ k, P8563649250708330009.f1 (k + 1) =
      2 ^ (P8563649250708330009.f1 k % 4) := by
    intro k
    have h := SequenceMachineLib.rec_of_le ([0] : List ℕ)
      (fun n f1 => 2 ^ (f1 (n - 1) % 4)) (n := k + 1) (by simp)
    simpa [P8563649250708330009.f1] using h
  have hf1 : P8563649250708330009.f1 1 = 1 := by
    simpa [hf0] using hf_succ 0
  have hf2 : P8563649250708330009.f1 2 = 2 := by
    simpa [hf1] using hf_succ 1
  have hf3 : P8563649250708330009.f1 3 = 4 := by
    simpa [hf2] using hf_succ 2
  have hf4 : P8563649250708330009.f1 4 = 1 := by
    simpa [hf3] using hf_succ 3
  have hf_period : ∀ k, P8563649250708330009.f1 (k + 4) =
      P8563649250708330009.f1 (k + 1) := by
    intro k
    induction k with
    | zero => simp [hf4, hf1]
    | succ k ih =>
      have e1 : k + 1 + 4 = (k + 4) + 1 := by ring
      have e2 : k + 1 + 1 = (k + 1) + 1 := by ring
      rw [e1, e2, hf_succ (k + 4), hf_succ (k + 1), ih]
  have ha_succ : ∀ k, P8563649250708330009.a (k + 1) =
      P8563649250708330009.a k + P8563649250708330009.f1 (k + 1) := by
    intro k
    simp only [P8563649250708330009.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P8563649250708330009.a 0 = 0 := by
    simp [P8563649250708330009.a, hf0]
  have ha1 : P8563649250708330009.a 1 = 1 := by
    have h := ha_succ 0
    simpa [ha0, hf1] using h
  have ha2 : P8563649250708330009.a 2 = 3 := by
    have h := ha_succ 1
    simpa [ha1, hf2] using h
  have ha3 : P8563649250708330009.a 3 = 7 := by
    have h := ha_succ 2
    simpa [ha2, hf3] using h
  have hB0 : P4875298562657142387.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P4875298562657142387.a] using h
  have hB1 : P4875298562657142387.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P4875298562657142387.a] using h
  have hB2 : P4875298562657142387.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P4875298562657142387.a] using h
  have hB3 : P4875298562657142387.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P4875298562657142387.a] using h
  have hB_step : ∀ k, P4875298562657142387.a (k + 4) =
      P4875298562657142387.a (k + 3) + P4875298562657142387.a (k + 1) -
        P4875298562657142387.a k := by
    intro k
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k + 4) (by simp)
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 3 = k + 1 := by omega
    have e3 : k + 4 - 4 = k := by omega
    have l1 : k + 3 < k + 4 := by omega
    have l2 : k + 1 < k + 4 := by omega
    have l3 : k < k + 4 := by omega
    simpa [P4875298562657142387.a, e1, e2, e3, l1, l2, l3] using h
  have main : ∀ m, (P8563649250708330009.a m : ℤ) =
      P4875298562657142387.a m := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm : m < 4
    · interval_cases m <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have ih3 := ih (k + 3) (by omega)
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have ha4 : P8563649250708330009.a (k + 4) =
          P8563649250708330009.a (k + 3) + P8563649250708330009.f1 (k + 4) := by
        have h := ha_succ (k + 3)
        have e : k + 3 + 1 = k + 4 := by ring
        rwa [e] at h
      have hcast4 : (P8563649250708330009.a (k + 4) : ℤ) =
          (P8563649250708330009.a (k + 3) : ℤ) +
            (P8563649250708330009.f1 (k + 4) : ℤ) := by
        simp [ha4]
      have hcast1 : (P8563649250708330009.a (k + 1) : ℤ) =
          (P8563649250708330009.a k : ℤ) +
            (P8563649250708330009.f1 (k + 1) : ℤ) := by
        simp [ha_succ k]
      rw [hB_step k, ← ih3, ← ih1, ← ih0, hcast4, hf_period k, hcast1]
      ring
  simp only [A047357]
  simpa using main n
