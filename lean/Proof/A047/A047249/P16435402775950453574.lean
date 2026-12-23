import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[3*n-a(n-2)]` with `a(0)=3, a(1)=4` -/
theorem A047249.P16435402775950453574.correct : A047249.P16435402775950453574.Spec := by
  intro n
  have hf0 : P16435402775950453574.f1 0 = 3 := by
    simp [P16435402775950453574.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : P16435402775950453574.f1 1 = 4 := by
    simp [P16435402775950453574.f1, SequenceMachineLib.rec_of_lt]
  have hstep_f : ∀ m, 2 ≤ m → P16435402775950453574.f1 m =
      3 * (m : ℤ) - P16435402775950453574.f1 (m - 2) := by
    intro m hm
    have hm2 : m - 2 < m := by omega
    simp [P16435402775950453574.f1, SequenceMachineLib.rec_of_le, hm, hm2]
  have hf_form : ∀ t, P16435402775950453574.f1 (4 * t) = 6 * (t : ℤ) + 3 ∧
      P16435402775950453574.f1 (4 * t + 1) = 6 * (t : ℤ) + 4 ∧
      P16435402775950453574.f1 (4 * t + 2) = 6 * (t : ℤ) + 3 ∧
      P16435402775950453574.f1 (4 * t + 3) = 6 * (t : ℤ) + 5 := by
    intro t
    induction t with
    | zero =>
      have hf2 : P16435402775950453574.f1 2 = 3 := by
        have h := hstep_f 2 (by omega)
        rw [show (2 : ℕ) - 2 = 0 by omega, hf0] at h
        rw [h]
        norm_num
      have hf3 : P16435402775950453574.f1 3 = 5 := by
        have h := hstep_f 3 (by omega)
        rw [show (3 : ℕ) - 2 = 1 by omega, hf1] at h
        rw [h]
        norm_num
      exact ⟨by simpa using hf0, by simpa using hf1, by simpa using hf2,
        by simpa using hf3⟩
    | succ t ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have h0 : P16435402775950453574.f1 (4 * t + 4) = 6 * (t : ℤ) + 9 := by
        have h := hstep_f (4 * t + 4) (by omega)
        rw [show 4 * t + 4 - 2 = 4 * t + 2 by omega, ih2] at h
        rw [h]
        push_cast
        ring
      have h1 : P16435402775950453574.f1 (4 * t + 5) = 6 * (t : ℤ) + 10 := by
        have h := hstep_f (4 * t + 5) (by omega)
        rw [show 4 * t + 5 - 2 = 4 * t + 3 by omega, ih3] at h
        rw [h]
        push_cast
        ring
      have h2 : P16435402775950453574.f1 (4 * t + 6) = 6 * (t : ℤ) + 9 := by
        have h := hstep_f (4 * t + 6) (by omega)
        rw [show 4 * t + 6 - 2 = 4 * t + 4 by omega, h0] at h
        rw [h]
        push_cast
        ring
      have h3 : P16435402775950453574.f1 (4 * t + 7) = 6 * (t : ℤ) + 11 := by
        have h := hstep_f (4 * t + 7) (by omega)
        rw [show 4 * t + 7 - 2 = 4 * t + 5 by omega, h1] at h
        rw [h]
        push_cast
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (t + 1) = 4 * t + 4 by omega, h0]
        push_cast
        ring
      · rw [show 4 * (t + 1) + 1 = 4 * t + 5 by omega, h1]
        push_cast
        ring
      · rw [show 4 * (t + 1) + 2 = 4 * t + 6 by omega, h2]
        push_cast
        ring
      · rw [show 4 * (t + 1) + 3 = 4 * t + 7 by omega, h3]
        push_cast
        ring
  have hb0 : P13199548698468958868.a 0 = 3 := by
    simp [P13199548698468958868.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P13199548698468958868.a 1 = 4 := by
    simp [P13199548698468958868.a, SequenceMachineLib.rec_of_lt]
  have hb2 : P13199548698468958868.a 2 = 5 := by
    simp [P13199548698468958868.a, SequenceMachineLib.rec_of_lt]
  have hb3 : P13199548698468958868.a 3 = 9 := by
    simp [P13199548698468958868.a, SequenceMachineLib.rec_of_lt]
  have hstep_b : ∀ m, 4 ≤ m → P13199548698468958868.a m =
      P13199548698468958868.a (m - 1) + P13199548698468958868.a (m - 3) -
        P13199548698468958868.a (m - 4) := by
    intro m hm
    have hlt1 : m - 1 < m := by omega
    have hlt3 : m - 3 < m := by omega
    have hlt4 : m - 4 < m := by omega
    simp [P13199548698468958868.a, SequenceMachineLib.rec_of_le, hm, hlt1, hlt3, hlt4]
  have hb4 : P13199548698468958868.a 4 = 10 := by
    have h := hstep_b 4 (by omega)
    rw [show (4 : ℕ) - 1 = 3 by omega, show (4 : ℕ) - 3 = 1 by omega,
      show (4 : ℕ) - 4 = 0 by omega, hb3, hb1, hb0] at h
    rw [h]
    norm_num
  have hb5 : P13199548698468958868.a 5 = 11 := by
    have h := hstep_b 5 (by omega)
    rw [show (5 : ℕ) - 1 = 4 by omega, show (5 : ℕ) - 3 = 2 by omega,
      show (5 : ℕ) - 4 = 1 by omega, hb4, hb2, hb1] at h
    rw [h]
    norm_num
  have hb_pair : ∀ t,
      (P13199548698468958868.a (3 * t) = 6 * (t : ℤ) + 3 ∧
        P13199548698468958868.a (3 * t + 1) = 6 * (t : ℤ) + 4 ∧
        P13199548698468958868.a (3 * t + 2) = 6 * (t : ℤ) + 5) ∧
      (P13199548698468958868.a (3 * (t + 1)) = 6 * ((t + 1 : ℕ) : ℤ) + 3 ∧
        P13199548698468958868.a (3 * (t + 1) + 1) = 6 * ((t + 1 : ℕ) : ℤ) + 4 ∧
        P13199548698468958868.a (3 * (t + 1) + 2) = 6 * ((t + 1 : ℕ) : ℤ) + 5) := by
    intro t
    induction t with
    | zero =>
      exact ⟨⟨by simpa using hb0, by simpa using hb1, by simpa using hb2⟩,
        ⟨by simpa using hb3, by simpa using hb4, by simpa using hb5⟩⟩
    | succ t ih =>
      obtain ⟨⟨ih_t0, ih_t1, ih_t2⟩, ⟨ih_t10, ih_t11, ih_t12⟩⟩ := ih
      have e0 : P13199548698468958868.a (3 * t + 3) =
          6 * ((t + 1 : ℕ) : ℤ) + 3 := by
        have h := ih_t10
        rw [show 3 * (t + 1) = 3 * t + 3 by omega] at h
        exact h
      have e1 : P13199548698468958868.a (3 * t + 4) =
          6 * ((t + 1 : ℕ) : ℤ) + 4 := by
        have h := ih_t11
        rw [show 3 * (t + 1) + 1 = 3 * t + 4 by omega] at h
        exact h
      have e2 : P13199548698468958868.a (3 * t + 5) =
          6 * ((t + 1 : ℕ) : ℤ) + 5 := by
        have h := ih_t12
        rw [show 3 * (t + 1) + 2 = 3 * t + 5 by omega] at h
        exact h
      have g0 : P13199548698468958868.a (3 * t + 6) = 6 * (t : ℤ) + 15 := by
        have h := hstep_b (3 * t + 6) (by omega)
        rw [show 3 * t + 6 - 1 = 3 * t + 5 by omega,
          show 3 * t + 6 - 3 = 3 * t + 3 by omega,
          show 3 * t + 6 - 4 = 3 * t + 2 by omega, e2, e0, ih_t2] at h
        rw [h]
        push_cast
        ring
      have g1 : P13199548698468958868.a (3 * t + 7) = 6 * (t : ℤ) + 16 := by
        have h := hstep_b (3 * t + 7) (by omega)
        rw [show 3 * t + 7 - 1 = 3 * t + 6 by omega,
          show 3 * t + 7 - 3 = 3 * t + 4 by omega,
          show 3 * t + 7 - 4 = 3 * t + 3 by omega, g0, e1, e0] at h
        rw [h]
        push_cast
        ring
      have g2 : P13199548698468958868.a (3 * t + 8) = 6 * (t : ℤ) + 17 := by
        have h := hstep_b (3 * t + 8) (by omega)
        rw [show 3 * t + 8 - 1 = 3 * t + 7 by omega,
          show 3 * t + 8 - 3 = 3 * t + 5 by omega,
          show 3 * t + 8 - 4 = 3 * t + 4 by omega, g1, e2, e1] at h
        rw [h]
        push_cast
        ring
      refine ⟨⟨ih_t10, ih_t11, ih_t12⟩, ⟨?_, ?_, ?_⟩⟩
      · rw [show 3 * (t + 1 + 1) = 3 * t + 6 by omega, g0]
        push_cast
        ring
      · rw [show 3 * (t + 1 + 1) + 1 = 3 * t + 7 by omega, g1]
        push_cast
        ring
      · rw [show 3 * (t + 1 + 1) + 2 = 3 * t + 8 by omega, g2]
        push_cast
        ring
  have hb_form : ∀ t, P13199548698468958868.a (3 * t) = 6 * (t : ℤ) + 3 ∧
      P13199548698468958868.a (3 * t + 1) = 6 * (t : ℤ) + 4 ∧
      P13199548698468958868.a (3 * t + 2) = 6 * (t : ℤ) + 5 :=
    fun t => (hb_pair t).1
  have hp0 : ∀ t, ∀ l < 4 * t, P16435402775950453574.f1 l <
      P16435402775950453574.f1 (4 * t) := by
    intro t l hl
    rw [(hf_form t).1]
    have hr : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hl_eq : l = 4 * (l / 4) := by omega
      rw [hl_eq, (hf_form (l / 4)).1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 1 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 2 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.2.1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 3 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.2.2]
      omega
  have hp1 : ∀ t, ∀ l < 4 * t + 1, P16435402775950453574.f1 l <
      P16435402775950453574.f1 (4 * t + 1) := by
    intro t l hl
    rw [(hf_form t).2.1]
    have hr : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hl_eq : l = 4 * (l / 4) := by omega
      rw [hl_eq, (hf_form (l / 4)).1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 1 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 2 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.2.1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 3 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.2.2]
      omega
  have hp2not : ∀ t, ¬ ∀ l < 4 * t + 2, P16435402775950453574.f1 l <
      P16435402775950453574.f1 (4 * t + 2) := by
    intro t h
    have hlt := h (4 * t + 1) (by omega)
    rw [(hf_form t).2.1, (hf_form t).2.2.1] at hlt
    omega
  have hp3 : ∀ t, ∀ l < 4 * t + 3, P16435402775950453574.f1 l <
      P16435402775950453574.f1 (4 * t + 3) := by
    intro t l hl
    rw [(hf_form t).2.2.2]
    have hr : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hl_eq : l = 4 * (l / 4) := by omega
      rw [hl_eq, (hf_form (l / 4)).1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 1 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 2 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.2.1]
      omega
    · have hl_eq : l = 4 * (l / 4) + 3 := by omega
      rw [hl_eq, (hf_form (l / 4)).2.2.2]
      omega
  have hcount4 : ∀ t, Nat.count
      (fun j => ∀ l < j, P16435402775950453574.f1 l <
        P16435402775950453574.f1 j) (4 * t) = 3 * t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hc1 : Nat.count
          (fun j => ∀ l < j, P16435402775950453574.f1 l <
            P16435402775950453574.f1 j) (4 * t + 1) = 3 * t + 1 := by
        rw [Nat.count_succ, ih, if_pos (hp0 t)]
      have hc2 : Nat.count
          (fun j => ∀ l < j, P16435402775950453574.f1 l <
            P16435402775950453574.f1 j) (4 * t + 2) = 3 * t + 2 := by
        rw [show 4 * t + 2 = (4 * t + 1) + 1 by omega, Nat.count_succ, hc1,
          if_pos (hp1 t), show 3 * t + 1 + 1 = 3 * t + 2 by omega]
      have hc3 : Nat.count
          (fun j => ∀ l < j, P16435402775950453574.f1 l <
            P16435402775950453574.f1 j) (4 * t + 3) = 3 * t + 2 := by
        rw [show 4 * t + 3 = (4 * t + 2) + 1 by omega, Nat.count_succ, hc2,
          if_neg (hp2not t), add_zero]
      rw [show 4 * (t + 1) = (4 * t + 3) + 1 by omega, Nat.count_succ, hc3,
        if_pos (hp3 t), show 3 * t + 2 + 1 = 3 * (t + 1) by omega]
  have hcount1 : ∀ t, Nat.count
      (fun j => ∀ l < j, P16435402775950453574.f1 l <
        P16435402775950453574.f1 j) (4 * t + 1) = 3 * t + 1 := by
    intro t
    rw [Nat.count_succ, hcount4 t, if_pos (hp0 t)]
  have hcount2 : ∀ t, Nat.count
      (fun j => ∀ l < j, P16435402775950453574.f1 l <
        P16435402775950453574.f1 j) (4 * t + 2) = 3 * t + 2 := by
    intro t
    rw [show 4 * t + 2 = (4 * t + 1) + 1 by omega, Nat.count_succ, hcount1 t,
      if_pos (hp1 t), show 3 * t + 1 + 1 = 3 * t + 2 by omega]
  have hcount3 : ∀ t, Nat.count
      (fun j => ∀ l < j, P16435402775950453574.f1 l <
        P16435402775950453574.f1 j) (4 * t + 3) = 3 * t + 2 := by
    intro t
    rw [show 4 * t + 3 = (4 * t + 2) + 1 by omega, Nat.count_succ, hcount2 t,
      if_neg (hp2not t), add_zero]
  have hnth0 : ∀ k, SequenceMachineLib.nth (fun j => ∀ l < j,
      P16435402775950453574.f1 l < P16435402775950453574.f1 j) (3 * k) = 4 * k := by
    intro k
    rw [SequenceMachineLib.nth_eq, ← hcount4 k]
    exact Nat.nth_count (hp0 k)
  have hnth1 : ∀ k, SequenceMachineLib.nth (fun j => ∀ l < j,
      P16435402775950453574.f1 l < P16435402775950453574.f1 j) (3 * k + 1) = 4 * k + 1 := by
    intro k
    rw [SequenceMachineLib.nth_eq, ← hcount1 k]
    exact Nat.nth_count (hp1 k)
  have hnth2 : ∀ k, SequenceMachineLib.nth (fun j => ∀ l < j,
      P16435402775950453574.f1 l < P16435402775950453574.f1 j) (3 * k + 2) = 4 * k + 3 := by
    intro k
    rw [SequenceMachineLib.nth_eq, ← hcount3 k]
    exact Nat.nth_count (hp3 k)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hmod | hmod | hmod
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have eR : A047249 (3 * k + 1) = P13199548698468958868.a (3 * k) := by
      simp [A047249]
    rw [eR, (hb_form k).1]
    have ha : P16435402775950453574.a (3 * k) = P16435402775950453574.f1 (4 * k) := by
      simp [P16435402775950453574.a, hnth0 k]
    rw [ha, (hf_form k).1]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    have eR : A047249 (3 * k + 1 + 1) = P13199548698468958868.a (3 * k + 1) := by
      simp [A047249]
    rw [eR, (hb_form k).2.1]
    have ha : P16435402775950453574.a (3 * k + 1) =
        P16435402775950453574.f1 (4 * k + 1) := by
      simp [P16435402775950453574.a, hnth1 k]
    rw [ha, (hf_form k).2.1]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have eR : A047249 (3 * k + 2 + 1) = P13199548698468958868.a (3 * k + 2) := by
      simp [A047249]
    rw [eR, (hb_form k).2.2]
    have ha : P16435402775950453574.a (3 * k + 2) =
        P16435402775950453574.f1 (4 * k + 3) := by
      simp [P16435402775950453574.a, hnth2 k]
    rw [ha, (hf_form k).2.2.2]
