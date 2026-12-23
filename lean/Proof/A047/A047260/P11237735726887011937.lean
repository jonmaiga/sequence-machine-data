import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=2, a(1)=3` -/
theorem A047260.P11237735726887011937.correct : A047260.P11237735726887011937.Spec := by
  classical
  intro n
  have hg0 : A047260.P11237735726887011937.f1 0 = 2 := by
    simp [A047260.P11237735726887011937.f1, SequenceMachineLib.rec_of_lt]
  have hg1 : A047260.P11237735726887011937.f1 1 = 3 := by
    simp [A047260.P11237735726887011937.f1, SequenceMachineLib.rec_of_lt]
  have hbv0 : A047260.P13222535487743843889.a 0 = 0 := by
    simp [A047260.P13222535487743843889.a, SequenceMachineLib.rec_of_lt]
  have hbv1 : A047260.P13222535487743843889.a 1 = 1 := by
    simp [A047260.P13222535487743843889.a, SequenceMachineLib.rec_of_lt]
  have hbv2 : A047260.P13222535487743843889.a 2 = 4 := by
    simp [A047260.P13222535487743843889.a, SequenceMachineLib.rec_of_lt]
  have hbv3 : A047260.P13222535487743843889.a 3 = 5 := by
    simp [A047260.P13222535487743843889.a, SequenceMachineLib.rec_of_lt]
  have hg_rec : ∀ k : ℕ, 2 ≤ k →
      A047260.P11237735726887011937.f1 k =
        A047260.P11237735726887011937.f1 (k - 2) + 6 := by
    intro k hk
    have hlt : k - 2 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [2, 3]
      (fun n f => f (n - 2) + 6) k (by simpa using hk)
    simpa [A047260.P11237735726887011937.f1, hlt] using h
  have hb_rec : ∀ k : ℕ, 4 ≤ k →
      A047260.P13222535487743843889.a k =
        A047260.P13222535487743843889.a (k - 4) + 6 := by
    intro k hk
    have hlt : k - 4 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [0, 1, 4, 5]
      (fun n f => f (n - 4) + 6) k (by simpa using hk)
    simpa [A047260.P13222535487743843889.a, hlt] using h
  have hg_form : ∀ k : ℕ,
      (k % 2 = 0 → A047260.P11237735726887011937.f1 k = 2 + 3 * k) ∧
      (k % 2 = 1 → A047260.P11237735726887011937.f1 k = 3 * k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl
        · constructor
          · intro _
            simpa using hg0
          · intro h
            norm_num at h
        · constructor
          · intro h
            norm_num at h
          · intro _
            simpa using hg1
      · have hk2 : 2 ≤ k := by omega
        have ih2 := ih (k - 2) (by omega)
        have hrec := hg_rec k hk2
        constructor
        · intro hkmod
          have hprev := ih2.1 (by omega)
          rw [hrec, hprev]
          omega
        · intro hkmod
          have hprev := ih2.2 (by omega)
          rw [hrec, hprev]
          omega
  have hg_even : ∀ j : ℕ, j % 2 = 0 →
      A047260.P11237735726887011937.f1 j = 2 + 3 * j :=
    fun j hj => (hg_form j).1 hj
  have hg_odd : ∀ j : ℕ, j % 2 = 1 →
      A047260.P11237735726887011937.f1 j = 3 * j :=
    fun j hj => (hg_form j).2 hj
  have hb_form : ∀ k : ℕ,
      (k % 4 = 0 → A047260.P13222535487743843889.a k = 6 * (k / 4)) ∧
      (k % 4 = 1 → A047260.P13222535487743843889.a k = 6 * (k / 4) + 1) ∧
      (k % 4 = 2 → A047260.P13222535487743843889.a k = 6 * (k / 4) + 4) ∧
      (k % 4 = 3 → A047260.P13222535487743843889.a k = 6 * (k / 4) + 5) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro _
            simpa using hbv0
          · intro h
            norm_num at h
          · intro h
            norm_num at h
          · intro h
            norm_num at h
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro h
            norm_num at h
          · intro _
            simpa using hbv1
          · intro h
            norm_num at h
          · intro h
            norm_num at h
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro h
            norm_num at h
          · intro h
            norm_num at h
          · intro _
            simpa using hbv2
          · intro h
            norm_num at h
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro h
            norm_num at h
          · intro h
            norm_num at h
          · intro h
            norm_num at h
          · intro _
            simpa using hbv3
      · have hk4 : 4 ≤ k := by omega
        have ih4 := ih (k - 4) (by omega)
        have hrec := hb_rec k hk4
        obtain ⟨h0, h1, h2, h3⟩ := ih4
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hkmod
          have hprev := h0 (by omega)
          rw [hrec, hprev]
          omega
        · intro hkmod
          have hprev := h1 (by omega)
          rw [hrec, hprev]
          omega
        · intro hkmod
          have hprev := h2 (by omega)
          rw [hrec, hprev]
          omega
        · intro hkmod
          have hprev := h3 (by omega)
          rw [hrec, hprev]
          omega
  have hbmod : ∀ m : ℕ,
      A047260.P13222535487743843889.a m % 6 = 0 ∨
      A047260.P13222535487743843889.a m % 6 = 1 ∨
      A047260.P13222535487743843889.a m % 6 = 4 ∨
      A047260.P13222535487743843889.a m % 6 = 5 := by
    intro m
    have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · left
      have hbf := (hb_form m).1 hm
      omega
    · right
      left
      have hbf := (hb_form m).2.1 hm
      omega
    · right
      right
      left
      have hbf := (hb_form m).2.2.1 hm
      omega
    · right
      right
      right
      have hbf := (hb_form m).2.2.2 hm
      omega
  have hp_b : ∀ m : ℕ, ∀ j : ℕ,
      A047260.P11237735726887011937.f1 j ≠
        A047260.P13222535487743843889.a m := by
    intro m j hj
    have hbm := hbmod m
    have hjmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hjmod with hp | hp
    · have hg := hg_even j hp
      rcases hbm with hb | hb | hb | hb <;> omega
    · have hg := hg_odd j hp
      rcases hbm with hb | hb | hb | hb <;> omega
  have hnotmod : ∀ y : ℕ, y % 6 = 2 ∨ y % 6 = 3 →
      ¬ (∀ j : ℕ, A047260.P11237735726887011937.f1 j ≠ y) := by
    intro y hy hall
    rcases hy with hy | hy
    · have hy_eq : y = 6 * (y / 6) + 2 := by omega
      have hj2 : (2 * (y / 6)) % 2 = 0 := by omega
      have hg := hg_even (2 * (y / 6)) hj2
      have hcontra := hall (2 * (y / 6))
      apply hcontra
      rw [hg]
      omega
    · have hy_eq : y = 6 * (y / 6) + 3 := by omega
      have hj2 : (2 * (y / 6) + 1) % 2 = 1 := by omega
      have hg := hg_odd (2 * (y / 6) + 1) hj2
      have hcontra := hall (2 * (y / 6) + 1)
      apply hcontra
      rw [hg]
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, A047260.P11237735726887011937.f1 j ≠ x)
        (A047260.P13222535487743843889.a m) = m := by
    intro m
    induction m with
    | zero =>
      rw [hbv0]
      simp [Nat.count]
    | succ m ih =>
      have hmmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hform_m := hb_form m
      have hform_s := hb_form (m + 1)
      rcases hmmod with hm | hm | hm | hm
      · have hsucc_mod : (m + 1) % 4 = 1 := by omega
        have hbm := hform_m.1 hm
        have hbs := hform_s.2.1 hsucc_mod
        have hgap : A047260.P13222535487743843889.a (m + 1) =
            A047260.P13222535487743843889.a m + 1 := by omega
        rw [hgap]
        simp [Nat.count_succ, hp_b m, ih]
      · have hsucc_mod : (m + 1) % 4 = 2 := by omega
        have hbm := hform_m.2.1 hm
        have hbs := hform_s.2.2.1 hsucc_mod
        have hgap : A047260.P13222535487743843889.a (m + 1) =
            A047260.P13222535487743843889.a m + 3 := by omega
        have hnot1 : ¬ (∀ j : ℕ,
            A047260.P11237735726887011937.f1 j ≠
              A047260.P13222535487743843889.a m + 1) :=
          hnotmod _ (Or.inl (by omega))
        have hnot2 : ¬ (∀ j : ℕ,
            A047260.P11237735726887011937.f1 j ≠
              A047260.P13222535487743843889.a m + 2) :=
          hnotmod _ (Or.inr (by omega))
        have e3 : A047260.P13222535487743843889.a m + 3 =
            (A047260.P13222535487743843889.a m + 2) + 1 := by omega
        have e2 : A047260.P13222535487743843889.a m + 2 =
            (A047260.P13222535487743843889.a m + 1) + 1 := by omega
        rw [hgap]
        simp [e3, e2, Nat.count_succ, hnot1, hnot2, hp_b m, ih]
      · have hsucc_mod : (m + 1) % 4 = 3 := by omega
        have hbm := hform_m.2.2.1 hm
        have hbs := hform_s.2.2.2 hsucc_mod
        have hgap : A047260.P13222535487743843889.a (m + 1) =
            A047260.P13222535487743843889.a m + 1 := by omega
        rw [hgap]
        simp [Nat.count_succ, hp_b m, ih]
      · have hsucc_mod : (m + 1) % 4 = 0 := by omega
        have hbm := hform_m.2.2.2 hm
        have hbs := hform_s.1 hsucc_mod
        have hgap : A047260.P13222535487743843889.a (m + 1) =
            A047260.P13222535487743843889.a m + 1 := by omega
        rw [hgap]
        simp [Nat.count_succ, hp_b m, ih]
  have hnth_b : ∀ m : ℕ,
      Nat.nth (fun x => ∀ j, A047260.P11237735726887011937.f1 j ≠ x) m =
        A047260.P13222535487743843889.a m := by
    intro m
    have h2 : Nat.nth (fun x => ∀ j, A047260.P11237735726887011937.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, A047260.P11237735726887011937.f1 j ≠ x)
          (A047260.P13222535487743843889.a m)) =
        A047260.P13222535487743843889.a m :=
      Nat.nth_count (hp_b m)
    rw [hcount m] at h2
    exact h2
  have ha : A047260.P11237735726887011937.a n =
      A047260.P13222535487743843889.a n := by
    simpa [A047260.P11237735726887011937.a,
      SequenceMachineLib.nth_eq] using hnth_b n
  rw [ha]
  simp [A047260]
