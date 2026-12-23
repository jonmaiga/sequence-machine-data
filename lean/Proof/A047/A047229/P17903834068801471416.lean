import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[2*n, 3*n]` -/
theorem A047229.P17903834068801471416.correct : A047229.P17903834068801471416.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, A047229.P17903834068801471416.f1 j = 2 * j := by
    intro j
    simp only [A047229.P17903834068801471416.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j : ℕ, A047229.P17903834068801471416.f2 j = 3 * j := by
    intro j
    simp only [A047229.P17903834068801471416.f2, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ,
      ((∃ j, A047229.P17903834068801471416.f1 j = x) ∨
        ∃ j, A047229.P17903834068801471416.f2 j = x) ↔ x % 2 = 0 ∨ x % 3 = 0 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1] at hj
        clear hf1 hf2
        omega
      · rw [hf2] at hj
        clear hf1 hf2
        omega
    · intro hx
      rcases hx with hx | hx
      · left
        exact ⟨x / 2, by rw [hf1]; clear hf1 hf2; omega⟩
      · right
        exact ⟨x / 3, by rw [hf2]; clear hf1 hf2; omega⟩
  have hcount : ∀ m : ℕ,
      Nat.count (fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) m =
        m - m / 2 + (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 1 ∨ m % 6 = 5
      · have hpm : ¬ ((∃ j, A047229.P17903834068801471416.f1 j = m) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = m) := by
          intro hp
          rcases hp with ⟨j, hj⟩ | ⟨j, hj⟩
          · rw [hf1] at hj
            clear hf1 hf2 hp_iff IH
            omega
          · rw [hf2] at hj
            clear hf1 hf2 hp_iff IH
            omega
        rw [if_neg hpm]
        clear hpm hp_iff hf1 hf2 IH
        omega
      · have hpm : (∃ j, A047229.P17903834068801471416.f1 j = m) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = m := by
          apply (hp_iff m).mpr
          clear hp_iff hf1 hf2 IH
          omega
        rw [if_pos hpm]
        clear hpm hp_iff hf1 hf2 IH
        omega
  have hnth : ∀ k : ℕ,
      Nat.nth (fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) k =
        6 * (k / 4) +
          (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) := by
    intro k
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hFval : 6 * (k / 4) +
          (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) =
          6 * (k / 4) := by
        simp [hr]
      have hpF : (∃ j, A047229.P17903834068801471416.f1 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) ∨
          ∃ j, A047229.P17903834068801471416.f2 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) := by
        rw [hFval]
        apply (hp_iff _).mpr
        clear hf1 hf2 hp_iff hcount hFval
        omega
      have hcountF : Nat.count (fun x =>
          (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = x)
          (6 * (k / 4) +
            (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) = k := by
        rw [hcount, hFval]
        clear hf1 hf2 hp_iff hcount hFval hpF
        omega
      have h := Nat.nth_count (p := fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) hpF
      rw [hcountF] at h
      exact h
    · have hFval : 6 * (k / 4) +
          (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) =
          6 * (k / 4) + 2 := by
        simp [hr]
      have hpF : (∃ j, A047229.P17903834068801471416.f1 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) ∨
          ∃ j, A047229.P17903834068801471416.f2 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) := by
        rw [hFval]
        apply (hp_iff _).mpr
        clear hf1 hf2 hp_iff hcount hFval
        omega
      have hcountF : Nat.count (fun x =>
          (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = x)
          (6 * (k / 4) +
            (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) = k := by
        rw [hcount, hFval]
        clear hf1 hf2 hp_iff hcount hFval hpF
        omega
      have h := Nat.nth_count (p := fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) hpF
      rw [hcountF] at h
      exact h
    · have hFval : 6 * (k / 4) +
          (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) =
          6 * (k / 4) + 3 := by
        simp [hr]
      have hpF : (∃ j, A047229.P17903834068801471416.f1 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) ∨
          ∃ j, A047229.P17903834068801471416.f2 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) := by
        rw [hFval]
        apply (hp_iff _).mpr
        clear hf1 hf2 hp_iff hcount hFval
        omega
      have hcountF : Nat.count (fun x =>
          (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = x)
          (6 * (k / 4) +
            (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) = k := by
        rw [hcount, hFval]
        clear hf1 hf2 hp_iff hcount hFval hpF
        omega
      have h := Nat.nth_count (p := fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) hpF
      rw [hcountF] at h
      exact h
    · have hFval : 6 * (k / 4) +
          (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) =
          6 * (k / 4) + 4 := by
        simp [hr]
      have hpF : (∃ j, A047229.P17903834068801471416.f1 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) ∨
          ∃ j, A047229.P17903834068801471416.f2 j =
            6 * (k / 4) +
              (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) := by
        rw [hFval]
        apply (hp_iff _).mpr
        clear hf1 hf2 hp_iff hcount hFval
        omega
      have hcountF : Nat.count (fun x =>
          (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = x)
          (6 * (k / 4) +
            (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4)) = k := by
        rw [hcount, hFval]
        clear hf1 hf2 hp_iff hcount hFval hpF
        omega
      have h := Nat.nth_count (p := fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) hpF
      rw [hcountF] at h
      exact h
  have ha_eq : ∀ k : ℕ, A047229.P17903834068801471416.a k =
      Nat.nth (fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) k := by
    intro k
    simp only [A047229.P17903834068801471416.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hB0 : A047229.P14164567933214653390.a 0 = 0 := by
    simp only [A047229.P14164567933214653390.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) _ (n := 0) (by decide)]
    simp
  have hB1 : A047229.P14164567933214653390.a 1 = 2 := by
    simp only [A047229.P14164567933214653390.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) _ (n := 1) (by decide)]
    simp
  have hB2 : A047229.P14164567933214653390.a 2 = 3 := by
    simp only [A047229.P14164567933214653390.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) _ (n := 2) (by decide)]
    simp
  have hB3 : A047229.P14164567933214653390.a 3 = 4 := by
    simp only [A047229.P14164567933214653390.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) _ (n := 3) (by decide)]
    simp
  have hB4 : A047229.P14164567933214653390.a 4 = 6 := by
    simp only [A047229.P14164567933214653390.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) _ (n := 4) (by decide)]
    simp
  have hBstep : ∀ k : ℕ, 5 ≤ k →
      A047229.P14164567933214653390.a k =
        A047229.P14164567933214653390.a (k - 1) +
          A047229.P14164567933214653390.a (k - 4) -
          A047229.P14164567933214653390.a (k - 5) := by
    intro k hk
    simp only [A047229.P14164567933214653390.a]
    rw [SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ) _ (n := k) (by simpa using hk)]
    simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
  have hBper : ∀ m : ℕ,
      A047229.P14164567933214653390.a (m + 4) =
        A047229.P14164567933214653390.a m + 6 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m = 0
      · subst hm
        show A047229.P14164567933214653390.a 4 =
          A047229.P14164567933214653390.a 0 + 6
        rw [hB4, hB0]
        norm_num
      · have IHm := IH (m - 1) (by omega)
        have hstep := hBstep (m + 4) (by omega)
        rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 4 = m by omega,
          show m + 4 - 5 = m - 1 by omega] at hstep
        rw [show m - 1 + 4 = m + 3 by omega] at IHm
        rw [hstep, IHm]
        ring
  have hFper : ∀ k : ℕ,
      Nat.nth (fun x =>
        (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
          ∃ j, A047229.P17903834068801471416.f2 j = x) (k + 4) =
        Nat.nth (fun x =>
          (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = x) k + 6 := by
    intro k
    rw [hnth (k + 4), hnth k, show (k + 4) / 4 = k / 4 + 1 by omega,
      show (k + 4) % 4 = k % 4 by omega]
    ring
  have hmain : ∀ m : ℕ,
      A047229.P14164567933214653390.a m =
        (Nat.nth (fun x =>
          (∃ j, A047229.P17903834068801471416.f1 j = x) ∨
            ∃ j, A047229.P17903834068801471416.f2 j = x) m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hB0, hnth 0]
          norm_num
        · rw [hB1, hnth 1]
          norm_num
        · rw [hB2, hnth 2]
          norm_num
        · rw [hB3, hnth 3]
          norm_num
      · have IHm := IH (m - 4) (by omega)
        have hperB := hBper (m - 4)
        rw [show m - 4 + 4 = m by omega] at hperB
        have hperF := hFper (m - 4)
        rw [show m - 4 + 4 = m by omega] at hperF
        rw [hperB, hperF, IHm]
        push_cast
        ring
  have hR : A047229 (n + 1) =
      A047229.P14164567933214653390.a n := by
    show A047229.P14164567933214653390.a ((n + 1) - 1) =
      A047229.P14164567933214653390.a n
    rw [Nat.add_sub_cancel]
  rw [ha_eq n, hR, hmain n]
