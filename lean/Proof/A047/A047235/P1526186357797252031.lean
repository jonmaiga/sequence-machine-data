import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[xor(2, n), n]+n` -/
theorem A047235.P1526186357797252031.correct : A047235.P1526186357797252031.Spec := by
  intro n
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod1 : (2 * k) % 2 = 0 := by omega
      have hmod2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, Nat.bodd, hmod1, hmod2]
    | succ i =>
      have h1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have h2 : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ]
        have hd : (2 * k) / 2 = k := by omega
        rw [hd]
      have h3 : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ]
        have hd : (2 * k + 1) / 2 = k := by omega
        rw [hd]
      simp [Nat.testBit_xor, h1, h2, h3]
  have hx_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    have h : Nat.xor 1 (Nat.xor 1 (2 * k)) = 2 * k := by
      simp [← Nat.xor_assoc]
    rw [hx_even k] at h
    exact h
  have hx2_scaling_even : ∀ m : ℕ, Nat.xor 2 (2 * m) = 2 * Nat.xor 1 m := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod1 : (2 * m) % 2 = 0 := by omega
      have hmod2 : (2 * Nat.xor 1 m) % 2 = 0 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, Nat.bodd, hmod1, hmod2]
    | succ i =>
      have hd1 : (2 * m) / 2 = m := by omega
      have hd2 : (2 * Nat.xor 1 m) / 2 = Nat.xor 1 m := by omega
      simp [Nat.testBit_xor, Nat.testBit_succ, Nat.xor_div_two, hd1, hd2]
  have hx2_scaling_odd : ∀ m : ℕ, Nat.xor 2 (2 * m + 1) = 2 * Nat.xor 1 m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod1 : (2 * m + 1) % 2 = 1 := by omega
      have hmod2 : (2 * Nat.xor 1 m + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, Nat.bodd, hmod1, hmod2]
    | succ i =>
      have hd1 : (2 * m + 1) / 2 = m := by omega
      simp [Nat.testBit_xor, Nat.testBit_succ, Nat.xor_div_two, hd1]
      have hd2 : (2 * ((1 : ℕ) ^^^ m) + 1) / 2 = (1 : ℕ) ^^^ m := by omega
      rw [hd2, Nat.testBit_xor]
  have hx2_0 : ∀ k : ℕ, Nat.xor 2 (4 * k) = 4 * k + 2 := by
    intro k
    have e : 4 * k = 2 * (2 * k) := by ring
    rw [e, hx2_scaling_even, hx_even]
    ring
  have hx2_1 : ∀ k : ℕ, Nat.xor 2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    have e : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
    rw [e, hx2_scaling_odd, hx_even]
    ring
  have hx2_2 : ∀ k : ℕ, Nat.xor 2 (4 * k + 2) = 4 * k := by
    intro k
    have e : 4 * k + 2 = 2 * (2 * k + 1) := by ring
    rw [e, hx2_scaling_even, hx_odd]
    ring
  have hx2_3 : ∀ k : ℕ, Nat.xor 2 (4 * k + 3) = 4 * k + 1 := by
    intro k
    have e : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by ring
    rw [e, hx2_scaling_odd, hx_odd]
    ring
  have hP : ∀ j : ℕ, (P1526186357797252031.f1 j < P1526186357797252031.f2 j) ↔ (∃ k, j = 4 * k + 2 ∨ j = 4 * k + 3) := by
    intro j
    obtain ⟨k, r, hr, hj⟩ : ∃ k r, r < 4 ∧ j = 4 * k + r := ⟨j / 4, j % 4, Nat.mod_lt j (by norm_num), by omega⟩
    subst hj
    simp only [P1526186357797252031.f1, P1526186357797252031.f2, SequenceMachineLib.memo_apply]
    interval_cases r
    · simp only [add_zero, hx2_0 k]
      constructor
      · intro h
        exfalso
        omega
      · rintro ⟨t, ht | ht⟩ <;> omega
    · simp only [hx2_1 k]
      constructor
      · intro h
        exfalso
        omega
      · rintro ⟨t, ht | ht⟩ <;> omega
    · simp only [hx2_2 k]
      constructor
      · intro _
        exact ⟨k, Or.inl rfl⟩
      · rintro ⟨t, ht | ht⟩ <;> omega
    · simp only [hx2_3 k]
      constructor
      · intro _
        exact ⟨k, Or.inr rfl⟩
      · rintro ⟨t, ht | ht⟩ <;> omega
  have hp2 : ∀ t : ℕ, P1526186357797252031.f1 (4 * t + 2) < P1526186357797252031.f2 (4 * t + 2) :=
    fun t => (hP (4 * t + 2)).mpr ⟨t, Or.inl rfl⟩
  have hp3 : ∀ t : ℕ, P1526186357797252031.f1 (4 * t + 3) < P1526186357797252031.f2 (4 * t + 3) :=
    fun t => (hP (4 * t + 3)).mpr ⟨t, Or.inr rfl⟩
  have hn4 : ∀ t : ℕ, ¬ P1526186357797252031.f1 (4 * t + 4) < P1526186357797252031.f2 (4 * t + 4) := by
    intro t h
    obtain ⟨k, hk | hk⟩ := (hP (4 * t + 4)).mp h <;> omega
  have hn5 : ∀ t : ℕ, ¬ P1526186357797252031.f1 (4 * t + 5) < P1526186357797252031.f2 (4 * t + 5) := by
    intro t h
    obtain ⟨k, hk | hk⟩ := (hP (4 * t + 5)).mp h <;> omega
  have hstep2 : ∀ t : ℕ, Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 3) = Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 2) + 1 := by
    intro t
    rw [show 4 * t + 3 = (4 * t + 2) + 1 by ring, Nat.count_succ]
    simp [hp2 t]
  have hstep3 : ∀ t : ℕ, Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 4) = Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 3) + 1 := by
    intro t
    rw [show 4 * t + 4 = (4 * t + 3) + 1 by ring, Nat.count_succ]
    simp [hp3 t]
  have hstep4 : ∀ t : ℕ, Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 5) = Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 4) := by
    intro t
    rw [show 4 * t + 5 = (4 * t + 4) + 1 by ring, Nat.count_succ]
    simp [hn4 t]
  have hstep5 : ∀ t : ℕ, Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 6) = Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 5) := by
    intro t
    rw [show 4 * t + 6 = (4 * t + 5) + 1 by ring, Nat.count_succ]
    simp [hn5 t]
  have hcount2 : ∀ t : ℕ, Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 2) = 2 * t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      have e : 4 * (t + 1) + 2 = 4 * t + 6 := by ring
      rw [e, hstep5 t, hstep4 t, hstep3 t, hstep2 t, ih]
      ring
  have hcount3 : ∀ t : ℕ, Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 3) = 2 * t + 1 := by
    intro t
    rw [hstep2 t, hcount2 t]
  have hnth_even : ∀ t : ℕ, Nat.nth (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (2 * t) = 4 * t + 2 := by
    intro t
    have h : Nat.nth (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 2)) = 4 * t + 2 :=
      Nat.nth_count (hp2 t)
    rw [hcount2 t] at h
    exact h
  have hnth_odd : ∀ t : ℕ, Nat.nth (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (2 * t + 1) = 4 * t + 3 := by
    intro t
    have h : Nat.nth (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (Nat.count (fun j => P1526186357797252031.f1 j < P1526186357797252031.f2 j) (4 * t + 3)) = 4 * t + 3 :=
      Nat.nth_count (hp3 t)
    rw [hcount3 t] at h
    exact h
  have hB0 : A047235.P5560758299185322021.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2] : List ℤ) (fun n a => (6 * (n : ℤ)) - a (n - 1)) (n := 0) (by decide)
    simpa [A047235.P5560758299185322021.a] using h
  have hBsucc : ∀ n : ℕ, 1 ≤ n → A047235.P5560758299185322021.a n = 6 * (n : ℤ) - A047235.P5560758299185322021.a (n - 1) := by
    intro n hn
    have hnlt : n - 1 < n := by omega
    have hstep := SequenceMachineLib.rec_of_le ([2] : List ℤ) (fun n a => (6 * (n : ℤ)) - a (n - 1)) (n := n) (by simpa using hn)
    simp only [A047235.P5560758299185322021.a]
    rw [hstep]
    simp [hnlt]
  have hBform : ∀ t : ℕ, A047235.P5560758299185322021.a (2 * t) = 6 * (t : ℤ) + 2 ∧ A047235.P5560758299185322021.a (2 * t + 1) = 6 * (t : ℤ) + 4 := by
    intro t
    induction t with
    | zero =>
      constructor
      · norm_num [hB0]
      · have hr := hBsucc 1 (by omega)
        norm_num [hB0] at hr
        simpa using hr
    | succ t ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hmid : A047235.P5560758299185322021.a (2 * (t + 1)) = 6 * ((t + 1 : ℕ) : ℤ) + 2 := by
        have hr := hBsucc (2 * (t + 1)) (by omega)
        rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, ih1] at hr
        rw [hr]
        push_cast
        ring
      constructor
      · exact hmid
      · have hr := hBsucc (2 * (t + 1) + 1) (by omega)
        rw [show (2 * (t + 1) + 1) - 1 = 2 * (t + 1) by omega, hmid] at hr
        rw [hr]
        push_cast
        ring
  obtain ⟨t, ht | ht⟩ : ∃ t, n = 2 * t ∨ n = 2 * t + 1 := ⟨n / 2, by omega⟩
  · subst ht
    have ha : (P1526186357797252031.a (2 * t) : ℤ) = 6 * (t : ℤ) + 2 := by
      simp only [P1526186357797252031.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      rw [hnth_even t]
      push_cast
      ring
    have hb : A047235 (2 * t + 1) = 6 * (t : ℤ) + 2 := by
      simp only [A047235, Nat.add_sub_cancel]
      exact (hBform t).1
    rw [ha, hb]
  · subst ht
    have ha : (P1526186357797252031.a (2 * t + 1) : ℤ) = 6 * (t : ℤ) + 4 := by
      simp only [P1526186357797252031.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      rw [hnth_odd t]
      push_cast
      ring
    have hb : A047235 (2 * t + 1 + 1) = 6 * (t : ℤ) + 4 := by
      simp only [A047235, Nat.add_sub_cancel]
      exact (hBform t).2
    rw [ha, hb]
