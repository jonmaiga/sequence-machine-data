import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(3, n)-(n+1)]` -/
theorem A047262.P7567657202392566128.correct : A047262.P7567657202392566128.Spec := by
  intro n
  classical
  have hf1_cases : ∀ j : ℕ, (3 ∣ j ∧ P7567657202392566128.f1 j = -1) ∨
      (¬ 3 ∣ j ∧ P7567657202392566128.f1 j = 2 * (j : ℤ) - 1) := by
    intro j
    by_cases hj : 3 ∣ j
    · left
      refine ⟨hj, ?_⟩
      have hlcm : Nat.lcm 3 j = j := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd hj (dvd_refl j)
        · exact Nat.dvd_lcm_right 3 j
      simp only [P7567657202392566128.f1, SequenceMachineLib.memo_apply]
      rw [hlcm]
      push_cast
      ring
    · right
      refine ⟨hj, ?_⟩
      have hcop : Nat.Coprime 3 j := (Nat.prime_three.coprime_iff_not_dvd).mpr hj
      have hlcm : Nat.lcm 3 j = 3 * j := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd (dvd_mul_right 3 j) (dvd_mul_left j 3)
        · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left 3 j) (Nat.dvd_lcm_right 3 j)
      simp only [P7567657202392566128.f1, SequenceMachineLib.memo_apply]
      rw [hlcm]
      push_cast
      ring
  have hp_iff : ∀ x : ℕ, (∀ j, P7567657202392566128.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        obtain ⟨k, hk⟩ : ∃ k : ℕ, x = 6 * k + 1 := ⟨x / 6, by omega⟩
        have hjnot : ¬ 3 ∣ 3 * k + 1 := by
          rintro ⟨c, hc⟩
          omega
        rcases hf1_cases (3 * k + 1) with ⟨h3, _hf⟩ | ⟨_hnot, hf⟩
        · exact hjnot h3
        · apply h (3 * k + 1)
          rw [hf, hk]
          push_cast
          ring
      · intro hx
        obtain ⟨k, hk⟩ : ∃ k : ℕ, x = 6 * k + 3 := ⟨x / 6, by omega⟩
        have hjnot : ¬ 3 ∣ 3 * k + 2 := by
          rintro ⟨c, hc⟩
          omega
        rcases hf1_cases (3 * k + 2) with ⟨h3, _hf⟩ | ⟨_hnot, hf⟩
        · exact hjnot h3
        · apply h (3 * k + 2)
          rw [hf, hk]
          push_cast
          ring
    · intro hx j hj_eq
      rcases hf1_cases j with ⟨_hdvd, hf⟩ | ⟨hnot, hf⟩
      · rw [hf] at hj_eq
        omega
      · rw [hf] at hj_eq
        have hjmod : j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hjmod with hm | hm
        · have hx6 : x % 6 = 1 := by omega
          exact hx.1 hx6
        · have hx6 : x % 6 = 3 := by omega
          exact hx.2 hx6
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P7567657202392566128.f1 j ≠ (x : ℤ)) m =
      m - (m + 4) / 6 - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 1 ∨ m % 6 = 3
      · have hpm : ¬ ∀ j : ℕ, P7567657202392566128.f1 j ≠ (m : ℤ) := by
          intro hp
          obtain ⟨h1, h3⟩ := (hp_iff m).mp hp
          rcases hm with hm | hm
          · exact h1 hm
          · exact h3 hm
        rw [if_neg hpm]
        rcases hm with hm | hm <;> omega
      · have hm1 : m % 6 ≠ 1 := by omega
        have hm3 : m % 6 ≠ 3 := by omega
        have hpm : ∀ j : ℕ, P7567657202392566128.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨hm1, hm3⟩
        rw [if_pos hpm]
        omega
  have hb0 : P17301446676815896594.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 0 = 0
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 0) (by decide)
  have hb1 : P17301446676815896594.a 1 = 2 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 1 = 2
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 1) (by decide)
  have hb2 : P17301446676815896594.a 2 = 4 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 2 = 4
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 2) (by decide)
  have hb3 : P17301446676815896594.a 3 = 5 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 3 = 5
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 3) (by decide)
  have hstep : ∀ m : ℕ, 4 ≤ m →
      P17301446676815896594.a m = P17301446676815896594.a (m - 4) + 6 := by
    intro m hm
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) m =
      SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (m - 4) + 6
    have h := SequenceMachineLib.rec_of_le [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := m) (by simpa using hm)
    have hlt : m - 4 < m := by omega
    rw [h]
    simp [hlt]
  have hb : ∀ m : ℕ, P17301446676815896594.a m =
      6 * (m / 4) + (if m % 4 = 0 then 0 else if m % 4 = 1 then 2 else if m % 4 = 2 then 4 else 5) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m IH
    by_cases hm : m < 4
    · have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm4 with rfl | rfl | rfl | rfl <;> simp [hb0, hb1, hb2, hb3]
    · have hm4le : 4 ≤ m := by omega
      have hlt : m - 4 < m := by omega
      rw [hstep m hm4le, IH (m - 4) hlt]
      have hmod : (m - 4) % 4 = m % 4 := by omega
      have hdiv : (m - 4) / 4 + 1 = m / 4 := by omega
      rw [hmod]
      omega
  have hpB : ∀ k : ℕ, ∀ j, P7567657202392566128.f1 j ≠ (P17301446676815896594.a k : ℤ) := by
    intro k j
    rw [hb k]
    apply (hp_iff _).mpr
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;> simp [hr] <;> omega
  have hcountB : ∀ k : ℕ,
      Nat.count (fun x => ∀ j, P7567657202392566128.f1 j ≠ (x : ℤ)) (P17301446676815896594.a k) = k := by
    intro k
    rw [hb k, hcount]
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;> simp [hr] <;> omega
  have hnthB : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P7567657202392566128.f1 j ≠ (x : ℤ)) k =
        P17301446676815896594.a k := by
    intro k
    have h := Nat.nth_count (p := fun x => ∀ j, P7567657202392566128.f1 j ≠ (x : ℤ)) (hpB k)
    rw [hcountB k] at h
    exact h
  have ha_eq : P7567657202392566128.a n =
      Nat.nth (fun x => ∀ j, P7567657202392566128.f1 j ≠ (x : ℤ)) n := by
    simp only [P7567657202392566128.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [ha_eq, hnthB n]
  have hTarget : A047262 (n + 1) = (P17301446676815896594.a n : ℤ) := by
    simp [A047262]
  rw [hTarget]
