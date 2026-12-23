import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=2, a(1)=5` -/
theorem A047299.P6008261605488582626.correct : A047299.P6008261605488582626.Spec := by
  classical
  intro n
  have hf1_rec : ∀ k : ℕ, 2 ≤ k →
      A047299.P6008261605488582626.f1 k =
        7 + A047299.P6008261605488582626.f1 (k - 2) := by
    intro k hk
    have hlt : k - 2 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [2, 5]
      (fun n f => 7 + f (n - 2)) k (by simpa using hk)
    simpa [A047299.P6008261605488582626.f1, hlt] using h
  have hf10 : A047299.P6008261605488582626.f1 0 = 2 := by
    simp [A047299.P6008261605488582626.f1, SequenceMachineLib.rec_of_lt]
  have hf11 : A047299.P6008261605488582626.f1 1 = 5 := by
    simp [A047299.P6008261605488582626.f1, SequenceMachineLib.rec_of_lt]
  have hf_pair : ∀ t : ℕ,
      A047299.P6008261605488582626.f1 (2 * t) = 2 + 7 * t ∧
      A047299.P6008261605488582626.f1 (2 * t + 1) = 5 + 7 * t := by
    intro t
    induction t with
    | zero => simp [hf10, hf11]
    | succ t ih =>
        obtain ⟨ih0, ih1⟩ := ih
        constructor
        · rw [hf1_rec (2 * (t + 1)) (by omega)]
          have e : 2 * (t + 1) - 2 = 2 * t := by omega
          rw [e, ih0]
          ring
        · rw [hf1_rec (2 * (t + 1) + 1) (by omega)]
          have e : 2 * (t + 1) + 1 - 2 = 2 * t + 1 := by omega
          rw [e, ih1]
          ring
  have hPg : ∀ m : ℕ, ∀ j : ℕ,
      A047299.P6008261605488582626.f1 j ≠ (7 * m + 2) / 5 := by
    intro m j hj
    obtain ⟨t, ht⟩ : ∃ t, j = 2 * t ∨ j = 2 * t + 1 := ⟨j / 2, by omega⟩
    rcases ht with rfl | rfl
    · rw [(hf_pair t).1] at hj
      omega
    · rw [(hf_pair t).2] at hj
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, A047299.P6008261605488582626.f1 j ≠ x)
        ((7 * m + 2) / 5) = m := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
        have hstep : (7 * (m + 1) + 2) / 5 = (7 * m + 2) / 5 + 1 ∨
            (7 * (m + 1) + 2) / 5 = (7 * m + 2) / 5 + 2 := by omega
        rcases hstep with hstep | hstep
        · simp [hstep, Nat.count_succ, hPg m, ih]
        · have hnot : ¬ ∀ j : ℕ,
              A047299.P6008261605488582626.f1 j ≠ (7 * m + 2) / 5 + 1 := by
            intro hall
            have hdisj : m % 5 = 1 ∨ m % 5 = 3 := by omega
            rcases hdisj with hd | hd
            · have hj := hall (2 * (m / 5))
              rw [(hf_pair (m / 5)).1] at hj
              apply hj
              omega
            · have hj := hall (2 * (m / 5) + 1)
              rw [(hf_pair (m / 5)).2] at hj
              apply hj
              omega
          have h2eq : (7 * m + 2) / 5 + 2 = ((7 * m + 2) / 5 + 1) + 1 := by omega
          simp [hstep, h2eq, Nat.count_succ, hnot, hPg m, ih]
  have hnth : A047299.P6008261605488582626.a n = (7 * n + 2) / 5 := by
    have h2 : Nat.nth (fun x => ∀ j, A047299.P6008261605488582626.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, A047299.P6008261605488582626.f1 j ≠ x)
          ((7 * n + 2) / 5)) = (7 * n + 2) / 5 :=
      Nat.nth_count (hPg n)
    rw [hcount n] at h2
    have h1 : A047299.P6008261605488582626.a n =
        Nat.nth (fun x => ∀ j, A047299.P6008261605488582626.f1 j ≠ x) n := by
      simp [A047299.P6008261605488582626.a, SequenceMachineLib.nth_eq]
    rw [h1]
    exact h2
  have hrhs : A047299 (n + 1) = (((7 * n + 2) / 5 : ℕ) : ℤ) := by
    have hb1 : ((7 * n + 2) / 5) * 5 ≤ 7 * n + 2 := by omega
    have hb2 : 7 * n + 2 < (((7 * n + 2) / 5) + 1) * 5 := by omega
    have hb1q : ((((7 * n + 2) / 5 : ℕ) : ℚ) * 5 ≤ ((7 * n + 2 : ℕ) : ℚ)) := by
      exact_mod_cast hb1
    have hb2q : ((7 * n + 2 : ℕ) : ℚ) <
        ((((7 * n + 2) / 5 : ℕ) : ℚ) + 1) * 5 := by
      exact_mod_cast hb2
    simp only [A047299, A047299.P833141866872838248.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      convert hb1q using 1
      push_cast
      ring
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      convert hb2q using 1
      push_cast
      ring
  rw [hrhs, hnth]
