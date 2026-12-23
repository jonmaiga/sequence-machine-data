import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+2, n%5+n]` -/
theorem A047204.P13545126295297851364.correct : A047204.P13545126295297851364.Spec := by
  intro n
  have hb0 : P10850442423767892952.a 0 = 3 := by
    have hlt : 0 < ([3] : List ℤ).length := Nat.succ_pos 0
    show SequenceMachineLib.rec ([3] : List ℤ)
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) 0 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb_succ : ∀ k : ℕ, P10850442423767892952.a (k + 1) =
      5 * ((k : ℤ) + 2) - P10850442423767892952.a k - 3 := by
    intro k
    have hle : ([3] : List ℤ).length ≤ k + 1 :=
      Nat.succ_le_succ (Nat.zero_le k)
    show SequenceMachineLib.rec ([3] : List ℤ)
        (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) (k + 1) =
      5 * ((k : ℤ) + 2) -
        SequenceMachineLib.rec ([3] : List ℤ)
          (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) k - 3
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show k < k + 1 by omega)]
    push_cast
    ring
  have hb_pair : ∀ m : ℕ,
      P10850442423767892952.a (2 * m) = 5 * (m : ℤ) + 3 ∧
        P10850442423767892952.a (2 * m + 1) = 5 * (m : ℤ) + 4 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P10850442423767892952.a 0 = 5 * (0 : ℤ) + 3
        rw [hb0]
        norm_num
      · show P10850442423767892952.a (0 + 1) = 5 * (0 : ℤ) + 4
        rw [hb_succ 0, hb0]
        norm_num
    | succ m ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have h_even_next : P10850442423767892952.a (2 * (m + 1)) =
          5 * (((m + 1 : ℕ) : ℤ)) + 3 := by
        have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [e1, hb_succ (2 * m + 1), ih_odd]
        push_cast
        ring
      have h_odd_next : P10850442423767892952.a (2 * (m + 1) + 1) =
          5 * (((m + 1 : ℕ) : ℤ)) + 4 := by
        have e2 : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by ring
        rw [e2, hb_succ (2 * (m + 1)), h_even_next]
        push_cast
        ring
      exact ⟨h_even_next, h_odd_next⟩
  have hp_iff : ∀ j : ℕ,
      (P13545126295297851364.f1 j < P13545126295297851364.f2 j) ↔
        (j % 5 = 3 ∨ j % 5 = 4) := by
    intro j
    have hf1 : P13545126295297851364.f1 j = j + 2 := by
      simp [P13545126295297851364.f1]
    have hf2 : P13545126295297851364.f2 j = j % 5 + j := by
      simp [P13545126295297851364.f2]
    rw [hf1, hf2]
    have hmod : j % 5 < 5 := Nat.mod_lt j (show 0 < 5 by norm_num)
    omega
  have ht3 : ∀ m : ℕ,
      P13545126295297851364.f1 (5 * m + 3) <
        P13545126295297851364.f2 (5 * m + 3) := by
    intro m
    rw [hp_iff]
    have hmod : (5 * m + 3) % 5 = 3 := by omega
    rw [hmod]
    exact Or.inl rfl
  have ht4plain : ∀ m : ℕ,
      P13545126295297851364.f1 (5 * m + 4) <
        P13545126295297851364.f2 (5 * m + 4) := by
    intro m
    rw [hp_iff]
    have hmod : (5 * m + 4) % 5 = 4 := by omega
    rw [hmod]
    exact Or.inr rfl
  have ht4off : ∀ m : ℕ,
      P13545126295297851364.f1 ((5 * m + 3) + 1) <
        P13545126295297851364.f2 ((5 * m + 3) + 1) := by
    intro m
    rw [hp_iff]
    have hmod : ((5 * m + 3) + 1) % 5 = 4 := by omega
    rw [hmod]
    exact Or.inr rfl
  have hf_off2 : ∀ m : ℕ,
      ¬ P13545126295297851364.f1 ((5 * m + 3) + 2) <
        P13545126295297851364.f2 ((5 * m + 3) + 2) := by
    intro m
    rw [hp_iff]
    have hmod : ((5 * m + 3) + 2) % 5 = 0 := by omega
    rw [hmod]
    simp
  have hf_off3 : ∀ m : ℕ,
      ¬ P13545126295297851364.f1 ((5 * m + 3) + 3) <
        P13545126295297851364.f2 ((5 * m + 3) + 3) := by
    intro m
    rw [hp_iff]
    have hmod : ((5 * m + 3) + 3) % 5 = 1 := by omega
    rw [hmod]
    simp
  have hf_off4 : ∀ m : ℕ,
      ¬ P13545126295297851364.f1 ((5 * m + 3) + 4) <
        P13545126295297851364.f2 ((5 * m + 3) + 4) := by
    intro m
    rw [hp_iff]
    have hmod : ((5 * m + 3) + 4) % 5 = 2 := by omega
    rw [hmod]
    simp
  have hcount3 : ∀ m : ℕ,
      Nat.count (fun j => P13545126295297851364.f1 j <
        P13545126295297851364.f2 j) (5 * m + 3) = 2 * m := by
    intro m
    induction m with
    | zero =>
      show Nat.count (fun j => P13545126295297851364.f1 j <
        P13545126295297851364.f2 j) 3 = 0
      rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.count_succ,
        show (2 : ℕ) = 1 + 1 by norm_num, Nat.count_succ,
        show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ]
      simp [hp_iff]
    | succ m ih =>
      have c1 : Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 1) =
          Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) (5 * m + 3) + 1 := by
        rw [Nat.count_succ]
        simp [ht3 m]
      have c2 : Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 2) =
          Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 1) + 1 := by
        have e : (5 * m + 3) + 2 = ((5 * m + 3) + 1) + 1 := by ring
        rw [e, Nat.count_succ]
        simp [ht4off m]
      have c3 : Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 3) =
          Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 2) + 0 := by
        have e : (5 * m + 3) + 3 = ((5 * m + 3) + 2) + 1 := by ring
        rw [e, Nat.count_succ]
        simp [hf_off2 m]
      have c4 : Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 4) =
          Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 3) + 0 := by
        have e : (5 * m + 3) + 4 = ((5 * m + 3) + 3) + 1 := by ring
        rw [e, Nat.count_succ]
        simp [hf_off3 m]
      have c5 : Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 5) =
          Nat.count (fun j => P13545126295297851364.f1 j <
            P13545126295297851364.f2 j) ((5 * m + 3) + 4) + 0 := by
        have e : (5 * m + 3) + 5 = ((5 * m + 3) + 4) + 1 := by ring
        rw [e, Nat.count_succ]
        simp [hf_off4 m]
      have egoal : 5 * (m + 1) + 3 = (5 * m + 3) + 5 := by ring
      rw [egoal, c5, c4, c3, c2, c1, ih]
      ring
  have hcount4 : ∀ m : ℕ,
      Nat.count (fun j => P13545126295297851364.f1 j <
        P13545126295297851364.f2 j) (5 * m + 4) = 2 * m + 1 := by
    intro m
    have e : 5 * m + 4 = (5 * m + 3) + 1 := by ring
    rw [e, Nat.count_succ]
    simp [ht3 m, hcount3 m]
  have hnth_even : ∀ m : ℕ,
      Nat.nth (fun j => P13545126295297851364.f1 j <
        P13545126295297851364.f2 j) (2 * m) = 5 * m + 3 := by
    intro m
    have h : Nat.nth (fun j => P13545126295297851364.f1 j <
          P13545126295297851364.f2 j)
        (Nat.count (fun j => P13545126295297851364.f1 j <
          P13545126295297851364.f2 j) (5 * m + 3)) = 5 * m + 3 :=
      Nat.nth_count (ht3 m)
    rw [hcount3 m] at h
    exact h
  have hnth_odd : ∀ m : ℕ,
      Nat.nth (fun j => P13545126295297851364.f1 j <
        P13545126295297851364.f2 j) (2 * m + 1) = 5 * m + 4 := by
    intro m
    have h : Nat.nth (fun j => P13545126295297851364.f1 j <
          P13545126295297851364.f2 j)
        (Nat.count (fun j => P13545126295297851364.f1 j <
          P13545126295297851364.f2 j) (5 * m + 4)) = 5 * m + 4 :=
      Nat.nth_count (ht4plain m)
    rw [hcount4 m] at h
    exact h
  simp only [P13545126295297851364.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047204, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hnm : n = 2 * m := by omega
    rw [hnm, hnth_even m, (hb_pair m).1]
    push_cast
    ring
  · rw [hm, hnth_odd m, (hb_pair m).2]
    push_cast
    ring
