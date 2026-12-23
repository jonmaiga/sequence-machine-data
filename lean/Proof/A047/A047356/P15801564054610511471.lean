import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2-(1-n²)%4]` -/
theorem A047356.P15801564054610511471.correct : A047356.P15801564054610511471.Spec := by
  intro n
  have hfodd : ∀ t : ℕ, P15801564054610511471.f1 (2 * t + 1) = 2 := by
    intro t
    have hm : (4 * t * (t + 1)) % 4 = 0 := by
      rw [show 4 * t * (t + 1) = 4 * (t * (t + 1)) from by ring]
      omega
    have hmod : Int.tmod (1 - (2 * (t : ℤ) + 1) ^ 2) 4 = 0 := by
      have hx : (1 : ℤ) - (2 * (t : ℤ) + 1) ^ 2 = -(((4 * t * (t + 1) : ℕ)) : ℤ) := by
        push_cast
        ring
      have e4 : (4 : ℤ) = ((4 : ℕ) : ℤ) := by norm_num
      rw [hx, e4, Int.neg_tmod, ← Int.ofNat_tmod, hm] <;> norm_num
    simp only [P15801564054610511471.f1, SequenceMachineLib.memo_apply]
    push_cast
    omega
  have hfeven : ∀ t : ℕ, P15801564054610511471.f1 (2 * (t + 1)) = 5 := by
    intro t
    have hm : (4 * t * (t + 2) + 3) % 4 = 3 := by
      rw [show 4 * t * (t + 2) + 3 = 4 * (t * (t + 2)) + 3 from by ring]
      omega
    have hmod : Int.tmod (1 - (2 * ((t : ℤ) + 1)) ^ 2) 4 = -3 := by
      have hx : (1 : ℤ) - (2 * ((t : ℤ) + 1)) ^ 2 = -(((4 * t * (t + 2) + 3 : ℕ)) : ℤ) := by
        push_cast
        ring
      have e4 : (4 : ℤ) = ((4 : ℕ) : ℤ) := by norm_num
      rw [hx, e4, Int.neg_tmod, ← Int.ofNat_tmod, hm] <;> norm_num
    simp only [P15801564054610511471.f1, SequenceMachineLib.memo_apply]
    push_cast
    omega
  have hfp : ∀ m : ℕ, P15801564054610511471.f1 (m + 1) + P15801564054610511471.f1 (m + 1 + 1) = 7 := by
    intro m
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨t, ht⟩ := hm
      subst ht
      have a1 : P15801564054610511471.f1 (t + t + 1) = 2 := by
        rw [show t + t + 1 = 2 * t + 1 from by ring]
        exact hfodd t
      have a2 : P15801564054610511471.f1 (t + t + 1 + 1) = 5 := by
        rw [show t + t + 1 + 1 = 2 * (t + 1) from by ring]
        exact hfeven t
      omega
    · obtain ⟨t, ht⟩ := hm
      subst ht
      have a1 : P15801564054610511471.f1 (2 * t + 1 + 1) = 5 := by
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) from by ring]
        exact hfeven t
      have a2 : P15801564054610511471.f1 (2 * t + 1 + 1 + 1) = 2 := by
        rw [show 2 * t + 1 + 1 + 1 = 2 * (t + 1) + 1 from by ring]
        exact hfodd (t + 1)
      omega
  have hb_succ : ∀ k : ℕ, A047356.P11937709800670156664.a (k + 1) =
      7 * ((k : ℤ) + 2) - A047356.P11937709800670156664.a k - 10 := by
    intro k
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) (n := k + 1) (by simp)
    simp only [A047356.P11937709800670156664.a]
    rw [h]
    simp only [Nat.add_sub_cancel, show k < k + 1 from Nat.lt_succ_self k, if_true]
    push_cast
    ring
  have hb_zero : A047356.P11937709800670156664.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) (n := 0) (by simp)
    exact h
  have hb_one : A047356.P11937709800670156664.a 1 = 3 := by
    have h := hb_succ 0
    rw [hb_zero] at h
    simpa using h
  have ha_eq : ∀ k : ℕ, P15801564054610511471.a k =
      ∑ j ∈ Finset.range (k + 1), P15801564054610511471.f1 j := by
    intro k
    simp [P15801564054610511471.a]
  have ha_succ : ∀ k : ℕ, P15801564054610511471.a (k + 1) =
      P15801564054610511471.a k + P15801564054610511471.f1 (k + 1) := by
    intro k
    rw [ha_eq (k + 1), ha_eq k]
    exact Finset.sum_range_succ (fun j => P15801564054610511471.f1 j) (k + 1)
  have hf0 : P15801564054610511471.f1 0 = 1 := by
    simp only [P15801564054610511471.f1, SequenceMachineLib.memo_apply]
    decide
  have ha0 : P15801564054610511471.a 0 = 1 := by
    rw [ha_eq 0]
    simp [Finset.sum_range_succ, hf0]
  have ha1 : P15801564054610511471.a 1 = 3 := by
    have h : P15801564054610511471.a 1 = P15801564054610511471.a 0 + P15801564054610511471.f1 1 :=
      ha_succ 0
    have hf1 : P15801564054610511471.f1 1 = 2 := hfodd 0
    rw [h, ha0, hf1] <;> norm_num
  have key : ∀ m : ℕ, P15801564054610511471.a m =
      A047356.P11937709800670156664.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    rcases m with _ | _ | m
    · rw [ha0, hb_zero]
    · rw [ha1, hb_one]
    · change P15801564054610511471.a (m + 1 + 1) =
        A047356.P11937709800670156664.a (m + 1 + 1)
      have ihm : P15801564054610511471.a m =
          A047356.P11937709800670156664.a m := ih m (by omega)
      have h1 := ha_succ (m + 1)
      have h2 := ha_succ m
      have g1 := hb_succ (m + 1)
      have g2 := hb_succ m
      have hf := hfp m
      omega
  simp only [A047356, Nat.add_sub_cancel]
  exact key n
