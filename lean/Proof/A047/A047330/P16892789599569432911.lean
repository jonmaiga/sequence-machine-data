import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047356(n+1)+1]` -/
theorem A047330.P16892789599569432911.correct : A047330.P16892789599569432911.Spec := by
  classical
  let F : ℕ → ℕ := fun n => 7 * (n / 5) + n % 5 + (if 2 ≤ n % 5 then 1 else 0) + (if 3 ≤ n % 5 then 1 else 0)
  have hFdef : ∀ n, F n = 7 * (n / 5) + n % 5 + (if 2 ≤ n % 5 then 1 else 0) + (if 3 ≤ n % 5 then 1 else 0) := fun n => rfl
  have hF0 : ∀ q, F (5 * q) = 7 * q := by
    intro q
    have hd : (5 * q) / 5 = q := by omega
    have hm : (5 * q) % 5 = 0 := by omega
    simp only [hFdef, hd, hm]
    split_ifs <;> omega
  have hF1 : ∀ q, F (5 * q + 1) = 7 * q + 1 := by
    intro q
    have hd : (5 * q + 1) / 5 = q := by omega
    have hm : (5 * q + 1) % 5 = 1 := by omega
    simp only [hFdef, hd, hm]
    split_ifs <;> omega
  have hF2 : ∀ q, F (5 * q + 2) = 7 * q + 3 := by
    intro q
    have hd : (5 * q + 2) / 5 = q := by omega
    have hm : (5 * q + 2) % 5 = 2 := by omega
    simp only [hFdef, hd, hm]
    split_ifs <;> omega
  have hF3 : ∀ q, F (5 * q + 3) = 7 * q + 5 := by
    intro q
    have hd : (5 * q + 3) / 5 = q := by omega
    have hm : (5 * q + 3) % 5 = 3 := by omega
    simp only [hFdef, hd, hm]
    split_ifs <;> omega
  have hF4 : ∀ q, F (5 * q + 4) = 7 * q + 6 := by
    intro q
    have hd : (5 * q + 4) / 5 = q := by omega
    have hm : (5 * q + 4) % 5 = 4 := by omega
    simp only [hFdef, hd, hm]
    split_ifs <;> omega
  have hrep : ∀ n, ∃ q, n = 5 * q ∨ n = 5 * q + 1 ∨ n = 5 * q + 2 ∨ n = 5 * q + 3 ∨ n = 5 * q + 4 := by
    intro n
    refine ⟨n / 5, ?_⟩
    have hlt : n % 5 < 5 := by omega
    have hdecomp : 5 * (n / 5) + n % 5 = n := by omega
    have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hcases with h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  have hB0 : A047356.P11937709800670156664.a 0 = 1 := by
    have hrec0 := SequenceMachineLib.rec_of_lt [1] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) (n := 0) (by show (0 : ℕ) < 1; omega)
    simpa [A047356.P11937709800670156664.a] using hrec0
  have hBsucc : ∀ n, A047356.P11937709800670156664.a (n + 1) = 7 * (((n + 1 : ℕ) : ℤ) + 1) - A047356.P11937709800670156664.a n - 10 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le [1] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) (n := n + 1) (by show (1 : ℕ) ≤ n + 1; omega)
    simp only [A047356.P11937709800670156664.a, SequenceMachineLib.memo_apply]
    rw [hrec]
    simp only [Nat.add_sub_cancel]
    split_ifs with hlt
    · push_cast
      ring
    · omega
  have hBpair : ∀ k, A047356.P11937709800670156664.a (2 * k) = 7 * k + 1 ∧ A047356.P11937709800670156664.a (2 * k + 1) = 7 * k + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hB0, ?_⟩
      have h := hBsucc 0
      rw [hB0] at h
      simpa using h
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hfirst : A047356.P11937709800670156664.a (2 * (k + 1)) = 7 * (k + 1) + 1 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hBsucc (2 * k + 1), ih1]
        push_cast
        ring
      have hsecond : A047356.P11937709800670156664.a (2 * (k + 1) + 1) = 7 * (k + 1) + 3 := by
        rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by ring, hBsucc (2 * (k + 1)), hfirst]
        push_cast
        ring
      exact ⟨hfirst, hsecond⟩
  have hf1eq : ∀ j, P16892789599569432911.f1 j = A047356.P11937709800670156664.a j + 1 := by
    intro j
    simp only [P16892789599569432911.f1, SequenceMachineLib.memo_apply, A047356, Nat.add_sub_cancel]
  have hf1pair : ∀ k, P16892789599569432911.f1 (2 * k) = 7 * k + 2 ∧ P16892789599569432911.f1 (2 * k + 1) = 7 * k + 4 := by
    intro k
    obtain ⟨h0, h1⟩ := hBpair k
    rw [hf1eq (2 * k), hf1eq (2 * k + 1), h0, h1]
    constructor <;> ring
  have hpred : ∀ x : ℕ, (∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 4 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [(hf1pair (x / 7)).1]
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [(hf1pair (x / 7)).2]
        omega
    · intro h j hj
      obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · rw [(hf1pair k).1] at hj
        have h2 := h.1
        omega
      · rw [(hf1pair k).2] at hj
        have h4 := h.2
        omega
  have hpFmod : ∀ n, F n % 7 ≠ 2 ∧ F n % 7 ≠ 4 := by
    intro n
    obtain ⟨q, rfl | rfl | rfl | rfl | rfl⟩ := hrep n
    · rw [hF0 q]; constructor <;> omega
    · rw [hF1 q]; constructor <;> omega
    · rw [hF2 q]; constructor <;> omega
    · rw [hF3 q]; constructor <;> omega
    · rw [hF4 q]; constructor <;> omega
  have hFrec : ∀ n, 6 ≤ n → (F n : ℤ) = (F (n - 1) : ℤ) + (F (n - 5) : ℤ) - (F (n - 6) : ℤ) := by
    intro n hn6
    obtain ⟨q, rfl | rfl | rfl | rfl | rfl⟩ := hrep n
    · have hq2 : 2 ≤ q := by omega
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hc2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      have e1 : 5 * q - 1 = 5 * (q - 1) + 4 := by omega
      have e5 : 5 * q - 5 = 5 * (q - 1) := by omega
      have e6 : 5 * q - 6 = 5 * (q - 2) + 4 := by omega
      rw [e1, e5, e6, hF0 q, hF4 (q - 1), hF0 (q - 1), hF4 (q - 2)]
      push_cast
      simp only [hc1, hc2]
      ring
    · have hq1 : 1 ≤ q := by omega
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have e1 : 5 * q + 1 - 1 = 5 * q := by omega
      have e5 : 5 * q + 1 - 5 = 5 * (q - 1) + 1 := by omega
      have e6 : 5 * q + 1 - 6 = 5 * (q - 1) := by omega
      rw [e1, e5, e6, hF1 q, hF0 q, hF1 (q - 1), hF0 (q - 1)]
      push_cast
      simp only [hc1]
      ring
    · have hq1 : 1 ≤ q := by omega
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have e1 : 5 * q + 2 - 1 = 5 * q + 1 := by omega
      have e5 : 5 * q + 2 - 5 = 5 * (q - 1) + 2 := by omega
      have e6 : 5 * q + 2 - 6 = 5 * (q - 1) + 1 := by omega
      rw [e1, e5, e6, hF2 q, hF1 q, hF2 (q - 1), hF1 (q - 1)]
      push_cast
      simp only [hc1]
      ring
    · have hq1 : 1 ≤ q := by omega
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have e1 : 5 * q + 3 - 1 = 5 * q + 2 := by omega
      have e5 : 5 * q + 3 - 5 = 5 * (q - 1) + 3 := by omega
      have e6 : 5 * q + 3 - 6 = 5 * (q - 1) + 2 := by omega
      rw [e1, e5, e6, hF3 q, hF2 q, hF3 (q - 1), hF2 (q - 1)]
      push_cast
      simp only [hc1]
      ring
    · have hq1 : 1 ≤ q := by omega
      have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have e1 : 5 * q + 4 - 1 = 5 * q + 3 := by omega
      have e5 : 5 * q + 4 - 5 = 5 * (q - 1) + 4 := by omega
      have e6 : 5 * q + 4 - 6 = 5 * (q - 1) + 3 := by omega
      rw [e1, e5, e6, hF4 q, hF3 q, hF4 (q - 1), hF3 (q - 1)]
      push_cast
      simp only [hc1]
      ring
  have hnum0 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 0 0 = 0 := by decide
  have hnum1 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 1 0 = 1 := by decide
  have hnum2 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 2 0 = 2 := by decide
  have hnum3 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 3 0 = 2 := by decide
  have hnum4 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 4 0 = 1 := by decide
  have hnum5 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 5 0 = 1 := by decide
  have hden0 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 0 0 = 1 := by decide
  have hden1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hden2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have hden3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have hden4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have hden5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have hden6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have ha_eq : ∀ n, A047330.P14598785486968771483.a n = SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047330.P14598785486968771483.a]
  have hog0 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero, hnum0]
  have hog1 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hog0, hnum1, hden0, hden1]
  have hog2 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hog0, hog1, hnum2, hden1, hden2]
  have hog3 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hog0, hog1, hog2, hnum3, hden1, hden2, hden3]
  have hog4 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hog0, hog1, hog2, hog3, hnum4, hden1, hden2, hden3, hden4]
  have hog5 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hog0, hog1, hog2, hog3, hog4, hnum5, hden1, hden2, hden3, hden4, hden5]
  have hFv0 : F 0 = 0 := by simpa using hF0 0
  have hFv1 : F 1 = 1 := by simpa using hF1 0
  have hFv2 : F 2 = 3 := by simpa using hF2 0
  have hFv3 : F 3 = 5 := by simpa using hF3 0
  have hFv4 : F 4 = 6 := by simpa using hF4 0
  have hFv5 : F 5 = 7 := by simpa using hF0 1
  have hB : ∀ n, A047330.P14598785486968771483.a n = (F n : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn6 : 6 ≤ n
    · have hfrec := hFrec n hn6
      have ih1 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) = (F (n - 1) : ℤ) := by
        have h := ih (n - 1) (by omega)
        rwa [ha_eq (n - 1)] at h
      have ih5 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) = (F (n - 5) : ℤ) := by
        have h := ih (n - 5) (by omega)
        rwa [ha_eq (n - 5)] at h
      have ih6 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) = (F (n - 6) : ℤ) := by
        have h := ih (n - 6) (by omega)
        rwa [ha_eq (n - 6)] at h
      have hlag := SequenceMachineLib.ogf_eq_lags [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by show 6 ≤ n; exact hn6) (by show 7 ≤ n + 1; omega)
      simp [Finset.sum_range_succ, hden1, hden2, hden3, hden4, hden5, hden6] at hlag
      rw [ha_eq n]
      omega
    · have hnlt : n < 6 := by omega
      interval_cases n
      all_goals simp [ha_eq, hog0, hog1, hog2, hog3, hog4, hog5, hFv0, hFv1, hFv2, hFv3, hFv4, hFv5]
  have count_step_true : ∀ x : ℕ, (∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) → Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (x + 1) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) x + 1 := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have count_step_false : ∀ x : ℕ, ¬ (∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) → Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (x + 1) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) x := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have hoff : ∀ q, Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 1) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 1 ∧ Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 2) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 2 ∧ Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 3) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 2 ∧ Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 4) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 3 ∧ Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 5) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 3 ∧ Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 6) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 4 ∧ Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 7) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 5 := by
    intro q
    have s0 : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 1) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) + 1 := by
      rw [show 7 * q + 1 = (7 * q) + 1 by ring]
      apply count_step_true
      apply (hpred _).mpr
      constructor <;> omega
    have s1 : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 2) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 1) + 1 := by
      rw [show 7 * q + 2 = (7 * q + 1) + 1 by ring]
      apply count_step_true
      apply (hpred _).mpr
      constructor <;> omega
    have s2 : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 3) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 2) := by
      rw [show 7 * q + 3 = (7 * q + 2) + 1 by ring]
      apply count_step_false
      intro h
      have hm := (hpred _).mp h
      omega
    have s3 : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 4) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 3) + 1 := by
      rw [show 7 * q + 4 = (7 * q + 3) + 1 by ring]
      apply count_step_true
      apply (hpred _).mpr
      constructor <;> omega
    have s4 : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 5) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 4) := by
      rw [show 7 * q + 5 = (7 * q + 4) + 1 by ring]
      apply count_step_false
      intro h
      have hm := (hpred _).mp h
      omega
    have s5 : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 6) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 5) + 1 := by
      rw [show 7 * q + 6 = (7 * q + 5) + 1 by ring]
      apply count_step_true
      apply (hpred _).mpr
      constructor <;> omega
    have s6 : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 7) = Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q + 6) + 1 := by
      rw [show 7 * q + 7 = (7 * q + 6) + 1 by ring]
      apply count_step_true
      apply (hpred _).mpr
      constructor <;> omega
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hcount7 : ∀ q, Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * q) = 5 * q := by
    intro q
    induction q with
    | zero => simp [Nat.count]
    | succ q ih =>
      obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hoff q
      have hstep : Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (7 * (q + 1)) = 5 * q + 5 := by
        rw [show 7 * (q + 1) = 7 * q + 7 by ring, o7, ih]
      omega
  have hcountF : ∀ n, Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (F n) = n := by
    intro n
    obtain ⟨q, rfl | rfl | rfl | rfl | rfl⟩ := hrep n
    · rw [hF0 q]
      exact hcount7 q
    · obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hoff q
      rw [hF1 q, o1, hcount7 q]
    · obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hoff q
      rw [hF2 q, o3, hcount7 q]
    · obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hoff q
      rw [hF3 q, o5, hcount7 q]
    · obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hoff q
      rw [hF4 q, o6, hcount7 q]
  have hpF : ∀ n, ∀ j, P16892789599569432911.f1 j ≠ ((F n : ℕ) : ℤ) := by
    intro n
    apply (hpred (F n)).mpr
    exact hpFmod n
  have hnth : ∀ n, Nat.nth (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) n = F n := by
    intro n
    have h : Nat.nth (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (Nat.count (fun x : ℕ => ∀ j, P16892789599569432911.f1 j ≠ (x : ℤ)) (F n)) = F n := Nat.nth_count (hpF n)
    rw [hcountF n] at h
    exact h
  intro n
  have hn : n + 1 - 1 = n := by omega
  simp only [P16892789599569432911.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, A047330, hn]
  rw [hnth n]
  exact (hB n).symm
