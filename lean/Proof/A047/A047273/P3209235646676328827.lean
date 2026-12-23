import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(or(1, n+1)+n)/3]` -/
theorem A047273.P3209235646676328827.correct : A047273.P3209235646676328827.Spec := by
  intro n
  have hlor : ∀ t : ℕ, Nat.lor 1 t = 2 * (t / 2) + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| t).testBit i = (2 * (t / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (2 * (t / 2) + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * (t / 2) + 1) / 2 = t / 2 := by omega
        rw [hdiv]
        simp
  have hp : ∀ j : ℕ, ((n : ℚ) < P3209235646676328827.f1 j) ↔
      3 * n < 2 * ((j + 1) / 2) + 1 + j := by
    intro j
    have hp0 : ((n : ℚ) < P3209235646676328827.f1 j) ↔
        3 * n < Nat.lor 1 (j + 1) + j := by
      simp only [P3209235646676328827.f1, SequenceMachineLib.memo_apply]
      constructor
      · intro h
        have h2 : (((3 * n : ℕ)) : ℚ) < ((Nat.lor 1 (j + 1) + j : ℕ) : ℚ) := by
          push_cast
          linarith
        exact_mod_cast h2
      · intro h
        have h1 : (((3 * n : ℕ)) : ℚ) < ((Nat.lor 1 (j + 1) + j : ℕ) : ℚ) := by
          exact_mod_cast h
        push_cast at h1
        linarith
    rw [hp0, hlor (j + 1)]
  have hnth_of : ∀ m : ℕ, 3 * n < 2 * ((m + 1) / 2) + 1 + m →
      (∀ j : ℕ, j < m → ¬ (3 * n < 2 * ((j + 1) / 2) + 1 + j)) →
      SequenceMachineLib.nth (fun j => (n : ℚ) < P3209235646676328827.f1 j) 0 = m := by
    intro m hm hm_not
    have hm_p : (n : ℚ) < P3209235646676328827.f1 m := (hp m).mpr hm
    have hnot : ∀ j : ℕ, j < m → ¬ ((n : ℚ) < P3209235646676328827.f1 j) := by
      intro j hj hjp
      exact hm_not j hj ((hp j).mp hjp)
    have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
        ¬ ((n : ℚ) < P3209235646676328827.f1 j)) →
        Nat.count (fun j => (n : ℚ) < P3209235646676328827.f1 j) k = 0 := by
      intro k
      induction k with
      | zero =>
          intro _
          rfl
      | succ k ih =>
          intro hk
          have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P3209235646676328827.f1 j) :=
            fun j hj => hk j (by omega)
          have hkk : ¬ ((n : ℚ) < P3209235646676328827.f1 k) := hk k (by omega)
          rw [Nat.count_succ, ih hk0]
          simp [hkk]
    have hcount := hcount_gen m hnot
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P3209235646676328827.f1 j) hm_p
    rw [hcount] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have hrec : ∀ m : ℕ, 4 ≤ m → P5050912492785340480.a m =
      2 * P5050912492785340480.a (m - 1) - 2 * P5050912492785340480.a (m - 2) +
      2 * P5050912492785340480.a (m - 3) - P5050912492785340480.a (m - 4) := by
    intro m hm
    have h1 : m - 1 < m := by omega
    have h2 : m - 2 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := m) (by simpa using hm)
    simp only [h1, h2, h3, h4, if_true] at h
    simpa only [P5050912492785340480.a] using h
  have hb0 : P5050912492785340480.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 0) (by decide)
    exact h
  have hb1 : P5050912492785340480.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 1) (by decide)
    exact h
  have hb2 : P5050912492785340480.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 2) (by decide)
    exact h
  have hb3 : P5050912492785340480.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 3) (by decide)
    exact h
  have hb_closed : ∀ k : ℕ, P5050912492785340480.a (4 * k) = 6 * (k : ℤ) ∧
      P5050912492785340480.a (4 * k + 1) = 6 * (k : ℤ) + 1 ∧
      P5050912492785340480.a (4 * k + 2) = 6 * (k : ℤ) + 3 ∧
      P5050912492785340480.a (4 * k + 3) = 6 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using hb0
        · simpa using hb1
        · simpa using hb2
        · simpa using hb3
    | succ k ih =>
        obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
        have h4val : P5050912492785340480.a (4 * k + 4) = 6 * (k : ℤ) + 6 := by
          have h := hrec (4 * k + 4) (by omega)
          rw [show 4 * k + 4 - 1 = 4 * k + 3 by omega,
            show 4 * k + 4 - 2 = 4 * k + 2 by omega,
            show 4 * k + 4 - 3 = 4 * k + 1 by omega,
            show 4 * k + 4 - 4 = 4 * k by omega] at h
          rw [ih3, ih2, ih1, ih0] at h
          omega
        have h5val : P5050912492785340480.a (4 * k + 5) = 6 * (k : ℤ) + 7 := by
          have h := hrec (4 * k + 5) (by omega)
          rw [show 4 * k + 5 - 1 = 4 * k + 4 by omega,
            show 4 * k + 5 - 2 = 4 * k + 3 by omega,
            show 4 * k + 5 - 3 = 4 * k + 2 by omega,
            show 4 * k + 5 - 4 = 4 * k + 1 by omega] at h
          rw [h4val, ih3, ih2, ih1] at h
          omega
        have h6val : P5050912492785340480.a (4 * k + 6) = 6 * (k : ℤ) + 9 := by
          have h := hrec (4 * k + 6) (by omega)
          rw [show 4 * k + 6 - 1 = 4 * k + 5 by omega,
            show 4 * k + 6 - 2 = 4 * k + 4 by omega,
            show 4 * k + 6 - 3 = 4 * k + 3 by omega,
            show 4 * k + 6 - 4 = 4 * k + 2 by omega] at h
          rw [h5val, h4val, ih3, ih2] at h
          omega
        have h7val : P5050912492785340480.a (4 * k + 7) = 6 * (k : ℤ) + 11 := by
          have h := hrec (4 * k + 7) (by omega)
          rw [show 4 * k + 7 - 1 = 4 * k + 6 by omega,
            show 4 * k + 7 - 2 = 4 * k + 5 by omega,
            show 4 * k + 7 - 3 = 4 * k + 4 by omega,
            show 4 * k + 7 - 4 = 4 * k + 3 by omega] at h
          rw [h6val, h5val, h4val, ih3] at h
          omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [show 4 * (k + 1) = 4 * k + 4 by ring, h4val]; push_cast; ring
        · rw [show 4 * (k + 1) + 1 = 4 * k + 5 by ring, h5val]; push_cast; ring
        · rw [show 4 * (k + 1) + 2 = 4 * k + 6 by ring, h6val]; push_cast; ring
        · rw [show 4 * (k + 1) + 3 = 4 * k + 7 by ring, h7val]; push_cast; ring
  obtain ⟨k, hk⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
    ⟨n / 4, by omega⟩
  rcases hk with rfl | rfl | rfl | rfl
  · have hnth := hnth_of (6 * k) (by omega) (by intro j hj hlt; omega)
    simp only [P3209235646676328827.a, A047273,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hnth, (hb_closed k).1]; push_cast; ring
  · have hnth := hnth_of (6 * k + 1) (by omega) (by intro j hj hlt; omega)
    simp only [P3209235646676328827.a, A047273,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hnth, (hb_closed k).2.1]; push_cast; ring
  · have hnth := hnth_of (6 * k + 3) (by omega) (by intro j hj hlt; omega)
    simp only [P3209235646676328827.a, A047273,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hnth, (hb_closed k).2.2.1]; push_cast; ring
  · have hnth := hnth_of (6 * k + 5) (by omega) (by intro j hj hlt; omega)
    simp only [P3209235646676328827.a, A047273,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hnth, (hb_closed k).2.2.2]; push_cast; ring
