import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(2, a(n-2))]` with `a(0)=0, a(1)=2` -/
theorem A047229.P13022821507536894507.correct : A047229.P13022821507536894507.Spec := by
  have hf0 : P13022821507536894507.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2] : List ℕ)
      (fun n f1 => Nat.choose 2 (f1 (n - 2))) (n := 0) (by norm_num)
    simpa [P13022821507536894507.f1] using h
  have hf1 : P13022821507536894507.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2] : List ℕ)
      (fun n f1 => Nat.choose 2 (f1 (n - 2))) (n := 1) (by norm_num)
    simpa [P13022821507536894507.f1] using h
  have hf_step : ∀ n : ℕ, 2 ≤ n →
      P13022821507536894507.f1 n = Nat.choose 2 (P13022821507536894507.f1 (n - 2)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 2] : List ℕ)
      (fun n f1 => Nat.choose 2 (f1 (n - 2))) (n := n) (by simpa using hn)
    simp only [P13022821507536894507.f1]
    rw [h]
    simp [show n - 2 < n by omega]
  have hf2 : P13022821507536894507.f1 2 = 1 := by
    simpa [hf0] using hf_step 2 (by norm_num)
  have hf3 : P13022821507536894507.f1 3 = 1 := by
    simpa [hf1] using hf_step 3 (by norm_num)
  have hf4 : P13022821507536894507.f1 4 = 2 := by
    simpa [hf2] using hf_step 4 (by norm_num)
  have hb0 : P14164567933214653390.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by norm_num)
    simpa [P14164567933214653390.a] using h
  have hb1 : P14164567933214653390.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by norm_num)
    simpa [P14164567933214653390.a] using h
  have hb2 : P14164567933214653390.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by norm_num)
    simpa [P14164567933214653390.a] using h
  have hb3 : P14164567933214653390.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by norm_num)
    simpa [P14164567933214653390.a] using h
  have hb4 : P14164567933214653390.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by norm_num)
    simpa [P14164567933214653390.a] using h
  have hb_step : ∀ n : ℕ, 5 ≤ n →
      P14164567933214653390.a n = P14164567933214653390.a (n - 1) +
        P14164567933214653390.a (n - 4) - P14164567933214653390.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    simp only [P14164567933214653390.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have ha_eq : ∀ n : ℕ, P13022821507536894507.a n =
      ∑ j ∈ Finset.range (n + 1), P13022821507536894507.f1 j := by
    intro n
    simp [P13022821507536894507.a]
  have ha_succ : ∀ n : ℕ, P13022821507536894507.a (n + 1) =
      P13022821507536894507.a n + P13022821507536894507.f1 (n + 1) := by
    intro n
    rw [ha_eq (n + 1), ha_eq n]
    exact Finset.sum_range_succ _ _
  have ha0 : P13022821507536894507.a 0 = 0 := by
    simp [ha_eq, Finset.sum_range_succ, hf0]
  have ha1 : P13022821507536894507.a 1 = 2 := by
    simpa [ha0, hf1] using ha_succ 0
  have ha2 : P13022821507536894507.a 2 = 3 := by
    simpa [ha1, hf2] using ha_succ 1
  have ha3 : P13022821507536894507.a 3 = 4 := by
    simpa [ha2, hf3] using ha_succ 2
  have ha4 : P13022821507536894507.a 4 = 6 := by
    simpa [ha3, hf4] using ha_succ 3
  have key : ∀ n : ℕ, ((P13022821507536894507.a n : ℤ) = P14164567933214653390.a n) ∧
      (1 ≤ n → P13022821507536894507.f1 n = 1 ∨ P13022821507536894507.f1 n = 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n <;>
          simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, hf1, hf2, hf3, hf4]
      · have hn5' : 5 ≤ n := by omega
        have ih1 := (ih (n - 1) (by omega)).1
        have ih4 := (ih (n - 4) (by omega)).1
        have ih5 := (ih (n - 5) (by omega)).1
        have mem4 := (ih (n - 4) (by omega)).2 (by omega)
        have mem2 := (ih (n - 2) (by omega)).2 (by omega)
        have e1 := hf_step n (by omega)
        have e2raw := hf_step (n - 2) (by omega)
        have e2 : P13022821507536894507.f1 (n - 2) =
            Nat.choose 2 (P13022821507536894507.f1 (n - 4)) := by
          rwa [show n - 2 - 2 = n - 4 by omega] at e2raw
        have hper : P13022821507536894507.f1 n = P13022821507536894507.f1 (n - 4) := by
          rw [e1, e2]
          rcases mem4 with h | h <;> rw [h] <;> decide
        have memn : P13022821507536894507.f1 n = 1 ∨ P13022821507536894507.f1 n = 2 := by
          rw [e1]
          rcases mem2 with h | h <;> rw [h] <;> decide
        have ha_n : (P13022821507536894507.a n : ℤ) =
            (P13022821507536894507.a (n - 1) : ℤ) + (P13022821507536894507.f1 n : ℤ) := by
          have h := ha_succ (n - 1)
          rw [show n - 1 + 1 = n by omega] at h
          exact_mod_cast h
        have ha_4 : (P13022821507536894507.a (n - 4) : ℤ) =
            (P13022821507536894507.a (n - 5) : ℤ) + (P13022821507536894507.f1 (n - 4) : ℤ) := by
          have h := ha_succ (n - 5)
          rw [show n - 5 + 1 = n - 4 by omega] at h
          exact_mod_cast h
        have hb_n := hb_step n hn5'
        have hperZ : (P13022821507536894507.f1 n : ℤ) =
            (P13022821507536894507.f1 (n - 4) : ℤ) := by exact_mod_cast hper
        refine ⟨?_, fun _ => memn⟩
        omega
  intro n
  have hA : A047229 (n + 1) = P14164567933214653390.a n := by
    show P14164567933214653390.a (n + 1 - 1) = P14164567933214653390.a n
    rw [Nat.add_sub_cancel]
  rw [hA]
  exact (key n).1
