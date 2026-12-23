import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=2, a(5)=1` -/
theorem A047295.P13568779239166294971.correct : A047295.P13568779239166294971.Spec := by
  have hf0 : P13568779239166294971.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P13568779239166294971.f1] using h
  have hf1 : P13568779239166294971.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P13568779239166294971.f1] using h
  have hf2 : P13568779239166294971.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P13568779239166294971.f1] using h
  have hf3 : P13568779239166294971.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 3) (by norm_num)
    simpa [P13568779239166294971.f1] using h
  have hf4 : P13568779239166294971.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 4) (by norm_num)
    simpa [P13568779239166294971.f1] using h
  have hf5 : P13568779239166294971.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 5) (by norm_num)
    simpa [P13568779239166294971.f1] using h
  have hf_pattern : ∀ n, 1 ≤ n → P13568779239166294971.f1 n =
      (if n % 5 = 3 ∨ n % 5 = 4 then 2 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hlt : n < 6
      · interval_cases n <;> simp [hf1, hf2, hf3, hf4, hf5]
      · push_neg at hlt
        have hrec := SequenceMachineLib.rec_of_le ([0, 1, 1, 2, 2, 1] : List ℕ)
          (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := n) (by simp; omega)
        have hf_eq : P13568779239166294971.f1 n =
            P13568779239166294971.f1 (n - 5) ^ P13568779239166294971.f1 (n - 2) := by
          simpa [P13568779239166294971.f1, show n - 5 < n by omega,
            show n - 2 < n by omega] using hrec
        have ih5 := ih (n - 5) (by omega) (by omega)
        have ih2 := ih (n - 2) (by omega) (by omega)
        rw [hf_eq, ih5, ih2]
        have hlt5 : n % 5 < 5 := Nat.mod_lt n (by norm_num)
        have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        rcases hr with hc | hc | hc | hc | hc
        all_goals
          have e1 : (n - 5) % 5 = n % 5 := by omega
          have e2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
          rw [e1, e2]
          simp [hc]
  have hf_periodic : ∀ n, 6 ≤ n → P13568779239166294971.f1 n =
      P13568779239166294971.f1 (n - 5) := by
    intro n hn
    rw [hf_pattern n (by omega), hf_pattern (n - 5) (by omega),
      show (n - 5) % 5 = n % 5 by omega]
  have hb0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hmain : ∀ n, ((∑ j ∈ Finset.range (n + 1), P13568779239166294971.f1 j) : ℤ) =
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hlt : n < 6
      · interval_cases n <;>
          norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hf5,
            hb0, hb1, hb2, hb3, hb4, hb5]
      · push_neg at hlt
        have hlag : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n =
            SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
            SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
            SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1]
            [1, -1, 0, 0, 0, -1, 1] n (by simp; omega) (by simp; omega)
          norm_num [Finset.sum_range_succ] at h
          linarith
        have hs1 := ih (n - 1) (by omega)
        have hs5 := ih (n - 5) (by omega)
        have hs6 := ih (n - 6) (by omega)
        have hSn : (∑ j ∈ Finset.range (n + 1), (P13568779239166294971.f1 j : ℤ)) =
            (∑ j ∈ Finset.range n, (P13568779239166294971.f1 j : ℤ)) +
            (P13568779239166294971.f1 n : ℤ) := Finset.sum_range_succ _ _
        have hS1 : (∑ j ∈ Finset.range ((n - 1) + 1), (P13568779239166294971.f1 j : ℤ)) =
            ∑ j ∈ Finset.range n, (P13568779239166294971.f1 j : ℤ) := by
          rw [show (n - 1) + 1 = n by omega]
        have hS5 : (∑ j ∈ Finset.range ((n - 5) + 1), (P13568779239166294971.f1 j : ℤ)) =
            (∑ j ∈ Finset.range (n - 5), (P13568779239166294971.f1 j : ℤ)) +
            (P13568779239166294971.f1 (n - 5) : ℤ) := Finset.sum_range_succ _ _
        have hS6 : (∑ j ∈ Finset.range ((n - 6) + 1), (P13568779239166294971.f1 j : ℤ)) =
            ∑ j ∈ Finset.range (n - 5), (P13568779239166294971.f1 j : ℤ) := by
          rw [show (n - 6) + 1 = n - 5 by omega]
        rw [hlag, ← hs1, ← hs5, ← hs6, hSn, hS1, hS5, hS6, hf_periodic n hlt]
        ring
  intro n
  simp only [P13568779239166294971.a, A047295,
    A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  push_cast
  exact hmain n
