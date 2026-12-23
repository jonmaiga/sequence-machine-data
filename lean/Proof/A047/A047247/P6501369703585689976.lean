import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=0, a(1)=1` -/
theorem A047247.P6501369703585689976.correct : A047247.P6501369703585689976.Spec := by
  classical
  intro n
  have hf_rec : ∀ k : ℕ, 2 ≤ k →
      A047247.P6501369703585689976.f1 k =
        A047247.P6501369703585689976.f1 (k - 2) + 6 := by
    intro k hk
    have hlt : k - 2 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [0, 1]
      (fun n f => f (n - 2) + 6) k (by simpa using hk)
    simpa [A047247.P6501369703585689976.f1, hlt] using h
  have hf0 : A047247.P6501369703585689976.f1 0 = 0 := by
    simp [A047247.P6501369703585689976.f1, SequenceMachineLib.rec_of_lt]
  have hf1val : A047247.P6501369703585689976.f1 1 = 1 := by
    simp [A047247.P6501369703585689976.f1, SequenceMachineLib.rec_of_lt]
  have hf_pair : ∀ k : ℕ,
      A047247.P6501369703585689976.f1 (2 * k) = 6 * k ∧
        A047247.P6501369703585689976.f1 (2 * k + 1) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => simp [hf0, hf1val]
    | succ k ih =>
        obtain ⟨ihe, iho⟩ := ih
        constructor
        · show A047247.P6501369703585689976.f1 (2 * (k + 1)) = 6 * (k + 1)
          have hr := hf_rec (2 * (k + 1)) (by omega)
          have e : 2 * (k + 1) - 2 = 2 * k := by omega
          rw [hr, e, ihe]
          ring
        · show A047247.P6501369703585689976.f1 (2 * (k + 1) + 1) = 6 * (k + 1) + 1
          have hr := hf_rec (2 * (k + 1) + 1) (by omega)
          have e : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
          rw [hr, e, iho]
          ring
  have hf_even : ∀ k : ℕ, A047247.P6501369703585689976.f1 (2 * k) = 6 * k := by
    intro k
    exact (hf_pair k).1
  have hf_odd : ∀ k : ℕ, A047247.P6501369703585689976.f1 (2 * k + 1) = 6 * k + 1 := by
    intro k
    exact (hf_pair k).2
  have hb_rec : ∀ k : ℕ, 4 ≤ k →
      A047247.P1831666042334594370.a k =
        A047247.P1831666042334594370.a (k - 4) + 6 := by
    intro k hk
    have hlt : k - 4 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [2, 3, 4, 5]
      (fun n f => f (n - 4) + 6) k (by simpa using hk)
    simpa [A047247.P1831666042334594370.a, hlt] using h
  have hb0 : A047247.P1831666042334594370.a 0 = 2 := by
    simp [A047247.P1831666042334594370.a, SequenceMachineLib.rec_of_lt]
  have hb1 : A047247.P1831666042334594370.a 1 = 3 := by
    simp [A047247.P1831666042334594370.a, SequenceMachineLib.rec_of_lt]
  have hb2 : A047247.P1831666042334594370.a 2 = 4 := by
    simp [A047247.P1831666042334594370.a, SequenceMachineLib.rec_of_lt]
  have hb3 : A047247.P1831666042334594370.a 3 = 5 := by
    simp [A047247.P1831666042334594370.a, SequenceMachineLib.rec_of_lt]
  have hb_block : ∀ q r : ℕ, r < 4 →
      A047247.P1831666042334594370.a (4 * q + r) = 6 * q + 2 + r := by
    intro q
    induction q with
    | zero =>
        intro r hr
        have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr4 with rfl | rfl | rfl | rfl <;> simp [hb0, hb1, hb2, hb3]
    | succ q ih =>
        intro r hr
        show A047247.P1831666042334594370.a (4 * (q + 1) + r) = 6 * (q + 1) + 2 + r
        have hrec := hb_rec (4 * (q + 1) + r) (by omega)
        have e : 4 * (q + 1) + r - 4 = 4 * q + r := by omega
        rw [hrec, e, ih r hr]
        ring
  have hb_form : ∀ m : ℕ,
      A047247.P1831666042334594370.a m = m + 2 * (m / 4) + 2 := by
    intro m
    have h := hb_block (m / 4) (m % 4) (by omega)
    have e : 4 * (m / 4) + m % 4 = m := by omega
    rw [e] at h
    rw [h]
    omega
  have hPg : ∀ m : ℕ, ∀ j : ℕ,
      A047247.P6501369703585689976.f1 j ≠ m + 2 * (m / 4) + 2 := by
    intro m j hj
    obtain ⟨k, hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    rcases hk with rfl | rfl
    · rw [hf_even k] at hj
      omega
    · rw [hf_odd k] at hj
      omega
  have hnot0 : ¬ ∀ j : ℕ, A047247.P6501369703585689976.f1 j ≠ 0 := by
    intro hall
    exact hall 0 hf0
  have hnot1 : ¬ ∀ j : ℕ, A047247.P6501369703585689976.f1 j ≠ 1 := by
    intro hall
    exact hall 1 hf1val
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, A047247.P6501369703585689976.f1 j ≠ x)
        (m + 2 * (m / 4) + 2) = m := by
    intro m
    induction m with
    | zero =>
        have e : 0 + 2 * (0 / 4) + 2 = 1 + 1 := by norm_num
        rw [e, Nat.count_succ, if_neg hnot1]
        have e1 : (1 : ℕ) = 0 + 1 := by norm_num
        rw [e1, Nat.count_succ, if_neg hnot0]
        simp [Nat.count]
    | succ m ih =>
        have hstep : m + 1 + 2 * ((m + 1) / 4) + 2 =
            (m + 2 * (m / 4) + 2) + 1 ∨
            m + 1 + 2 * ((m + 1) / 4) + 2 =
            (m + 2 * (m / 4) + 2) + 3 := by omega
        rcases hstep with hstep | hstep
        · rw [hstep, Nat.count_succ, if_pos (hPg m), ih]
        · have hm_eq : m = 4 * (m / 4) + 3 := by omega
          have hnot_step1 : ¬ ∀ j : ℕ,
              A047247.P6501369703585689976.f1 j ≠ (m + 2 * (m / 4) + 2) + 1 := by
            intro hall
            have hj := hall (2 * ((m / 4) + 1))
            rw [hf_even] at hj
            exact hj (by omega)
          have hnot_step2 : ¬ ∀ j : ℕ,
              A047247.P6501369703585689976.f1 j ≠ (m + 2 * (m / 4) + 2) + 2 := by
            intro hall
            have hj := hall (2 * ((m / 4) + 1) + 1)
            rw [hf_odd] at hj
            exact hj (by omega)
          have e3 : (m + 2 * (m / 4) + 2) + 3 = ((m + 2 * (m / 4) + 2) + 2) + 1 := by omega
          have e2 : (m + 2 * (m / 4) + 2) + 2 = ((m + 2 * (m / 4) + 2) + 1) + 1 := by omega
          rw [hstep, e3, Nat.count_succ, if_neg hnot_step2, e2, Nat.count_succ,
            if_neg hnot_step1, Nat.count_succ, if_pos (hPg m), ih]
  have hnth : A047247.P6501369703585689976.a n = n + 2 * (n / 4) + 2 := by
    have h2 : Nat.nth (fun x => ∀ j, A047247.P6501369703585689976.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, A047247.P6501369703585689976.f1 j ≠ x)
          (n + 2 * (n / 4) + 2)) = n + 2 * (n / 4) + 2 :=
      Nat.nth_count (hPg n)
    rw [hcount n] at h2
    have h1 : A047247.P6501369703585689976.a n =
        Nat.nth (fun x => ∀ j, A047247.P6501369703585689976.f1 j ≠ x) n := by
      simp [A047247.P6501369703585689976.a, SequenceMachineLib.nth_eq]
    rw [h1]
    exact h2
  have hrhs : A047247 (n + 1) =
      ((A047247.P1831666042334594370.a n) : ℤ) := by
    simp [A047247]
  rw [hrhs, hnth, hb_form n]
