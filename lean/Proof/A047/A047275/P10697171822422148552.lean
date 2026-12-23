import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=0, a(1)=1, a(2)=5` -/
theorem A047275.P10697171822422148552.correct : A047275.P10697171822422148552.Spec := by
  intro n
  have hf0 : P10697171822422148552.f1 0 = 0 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 5] : List ℕ)
      (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 0) (by decide)
  have hf1 : P10697171822422148552.f1 1 = 1 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 5] : List ℕ)
      (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 1) (by decide)
  have hf2 : P10697171822422148552.f1 2 = 5 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 5] : List ℕ)
      (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 2) (by decide)
  have hfstep : ∀ m : ℕ, 3 ≤ m →
      P10697171822422148552.f1 m = Nat.lor 1 (P10697171822422148552.f1 (m - 3)) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5] : List ℕ)
      (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := m) (by simpa using hm)
    simp only [P10697171822422148552.f1]
    rw [h]
    simp [show m - 3 < m by omega]
  have hf : ∀ m : ℕ, P10697171822422148552.f1 m =
      if m = 0 then 0 else if m % 3 = 2 then 5 else 1 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 3
    · interval_cases m <;> norm_num [hf0, hf1, hf2]
    · have hm3 : 3 ≤ m := by omega
      rw [hfstep m hm3, ih (m - 3) (by omega)]
      by_cases h3 : m - 3 = 0
      · obtain rfl : m = 3 := by omega
        decide
      · have hm0 : m ≠ 0 := by omega
        have hmod : (m - 3) % 3 = m % 3 := by omega
        rw [if_neg h3, if_neg hm0, hmod]
        by_cases h2 : m % 3 = 2
        · rw [if_pos h2]
          decide
        · rw [if_neg h2]
          decide
  have hf3 : P10697171822422148552.f1 3 = 1 := by
    rw [hf 3]
    norm_num
  have hb0 : P5945346147382635457.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
  have hb1 : P5945346147382635457.a 1 = 1 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
  have hb2 : P5945346147382635457.a 2 = 6 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
  have hb3 : P5945346147382635457.a 3 = 7 :=
    SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
  have hbstep : ∀ m : ℕ, 4 ≤ m →
      P5945346147382635457.a m =
        P5945346147382635457.a (m - 1) + P5945346147382635457.a (m - 3) -
          P5945346147382635457.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    simp only [P5945346147382635457.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hmain : ∀ k : ℕ, (P10697171822422148552.a k : ℤ) =
      P5945346147382635457.a k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;>
        simp [P10697171822422148552.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
    · have hk4 : 4 ≤ k := by omega
      have hf_eq : P10697171822422148552.f1 k =
          P10697171822422148552.f1 (k - 3) := by
        rw [hf k, hf (k - 3)]
        have hmod : (k - 3) % 3 = k % 3 := by omega
        rw [hmod, if_neg (show k ≠ 0 by omega),
          if_neg (show k - 3 ≠ 0 by omega)]
      have hSn : P10697171822422148552.a k =
          P10697171822422148552.a (k - 1) + P10697171822422148552.f1 k := by
        simp only [P10697171822422148552.a, SequenceMachineLib.memo_apply]
        have e : k - 1 + 1 = k := by omega
        rw [e, Finset.sum_range_succ]
      have hS3 : P10697171822422148552.a (k - 3) =
          P10697171822422148552.a (k - 4) + P10697171822422148552.f1 (k - 3) := by
        simp only [P10697171822422148552.a, SequenceMachineLib.memo_apply]
        have e : k - 4 + 1 = k - 3 := by omega
        rw [e, Finset.sum_range_succ]
      have hbk : P5945346147382635457.a k =
          (P10697171822422148552.a (k - 1) : ℤ) +
            (P10697171822422148552.a (k - 3) : ℤ) -
            (P10697171822422148552.a (k - 4) : ℤ) := by
        rw [hbstep k hk4, ← ih (k - 1) (by omega), ← ih (k - 3) (by omega),
          ← ih (k - 4) (by omega)]
      rw [hbk]
      have hSnZ : (P10697171822422148552.a k : ℤ) =
          (P10697171822422148552.a (k - 1) : ℤ) +
            (P10697171822422148552.f1 k : ℤ) := by
        exact_mod_cast hSn
      have hS3Z : (P10697171822422148552.a (k - 3) : ℤ) =
          (P10697171822422148552.a (k - 4) : ℤ) +
            (P10697171822422148552.f1 (k - 3) : ℤ) := by
        exact_mod_cast hS3
      have hf_eqZ : (P10697171822422148552.f1 k : ℤ) =
          (P10697171822422148552.f1 (k - 3) : ℤ) := by
        exact_mod_cast hf_eq
      rw [hSnZ, hf_eqZ, hS3Z]
      ring
  rw [hmain n]
  simp only [A047275, Nat.add_sub_cancel]
