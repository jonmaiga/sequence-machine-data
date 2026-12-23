import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[or(2, n)]+n]` -/
theorem A047251.P10538908782234938534.correct : A047251.P10538908782234938534.Spec := by
  intro n
  classical
  have hf2 : ∀ j : ℕ, P10538908782234938534.f2 j = Nat.lor 2 j := by
    intro j
    simp only [P10538908782234938534.f2, SequenceMachineLib.memo_apply]
  have hlor2 : ∀ j : ℕ, Nat.lor 2 j = j + (2 - 2 * ((j / 2) % 2)) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 2 j = 2 ||| j from rfl, Nat.testBit_lor]
    have hb : (j / 2) % 2 = 0 ∨ (j / 2) % 2 = 1 := by omega
    cases i with
    | zero =>
      have hmod : (j + (2 - 2 * ((j / 2) % 2))) % 2 = j % 2 := by
        rcases hb with hb | hb <;> omega
      simp [Nat.testBit_zero, hmod]
    | succ i =>
      cases i with
      | zero =>
        have hmod : ((j + (2 - 2 * ((j / 2) % 2))) / 2) % 2 = 1 := by
          rcases hb with hb | hb <;> omega
        simp only [Nat.testBit_succ]
        simp [Nat.testBit_zero, hmod]
      | succ i =>
        have hdiv : (j + (2 - 2 * ((j / 2) % 2))) / 2 / 2 = j / 2 / 2 := by
          rcases hb with hb | hb <;> omega
        simp only [Nat.testBit_succ, hdiv]
        simp
  have hp2_iff : ∀ x : ℕ, (∀ j, P10538908782234938534.f2 j ≠ x) ↔ x % 4 < 2 := by
    intro x
    constructor
    · intro h
      by_contra hx
      push_neg at hx
      apply h x
      rw [hf2, hlor2]
      have hb : (x / 2) % 2 = 1 := by omega
      omega
    · intro hx j
      rw [hf2, hlor2]
      intro heq
      have hge : 2 ≤ (j + (2 - 2 * ((j / 2) % 2))) % 4 := by omega
      rw [heq] at hge
      omega
  have hcount2 : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P10538908782234938534.f2 j ≠ x) m =
        2 * (m / 4) + min (m % 4) 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 < 2
      · have hpm : ∀ j, P10538908782234938534.f2 j ≠ m := (hp2_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P10538908782234938534.f2 j ≠ m :=
          fun hp => hm ((hp2_iff m).mp hp)
        rw [if_neg hpm]
        omega
  have hnth2 : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P10538908782234938534.f2 j ≠ x) k = k + 2 * (k / 2) := by
    intro k
    have hpC : ∀ j, P10538908782234938534.f2 j ≠ k + 2 * (k / 2) :=
      (hp2_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P10538908782234938534.f2 j ≠ x)
        (k + 2 * (k / 2)) = k := by
      rw [hcount2]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P10538908782234938534.f2 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hf1 : ∀ k : ℕ, P10538908782234938534.f1 k = 2 * k + 2 * (k / 2) := by
    intro k
    simp only [P10538908782234938534.f1, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth2]
    omega
  have hp1_iff : ∀ x : ℕ, (∀ j, P10538908782234938534.f1 j ≠ x) ↔
      x % 6 ≠ 0 ∧ x % 6 ≠ 2 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 6))
        rw [hf1]
        omega
      · intro hx
        apply h (2 * (x / 6) + 1)
        rw [hf1]
        omega
    · intro hx j
      rcases hx with ⟨hx0, hx2⟩
      rw [hf1]
      intro heq
      have hcases : x % 6 = 0 ∨ x % 6 = 2 := by omega
      omega
  have hcount1 : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) m =
        4 * (m / 6) + (m % 6) - min 2 (((m % 6) + 1) / 2) := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 ≠ 0 ∧ m % 6 ≠ 2
      · have hpm : ∀ j, P10538908782234938534.f1 j ≠ m := (hp1_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P10538908782234938534.f1 j ≠ m :=
          fun hp => hm ((hp1_iff m).mp hp)
        rw [if_neg hpm]
        omega
  have hnth1_0 : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (4 * k) = 6 * k + 1 := by
    intro k
    have hpC : ∀ j, P10538908782234938534.f1 j ≠ 6 * k + 1 :=
      (hp1_iff _).mpr ⟨by omega, by omega⟩
    have hcountC : Nat.count (fun x => ∀ j, P10538908782234938534.f1 j ≠ x)
        (6 * k + 1) = 4 * k := by
      rw [hcount1]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P10538908782234938534.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hnth1_1 : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (4 * k + 1) = 6 * k + 3 := by
    intro k
    have hpC : ∀ j, P10538908782234938534.f1 j ≠ 6 * k + 3 :=
      (hp1_iff _).mpr ⟨by omega, by omega⟩
    have hcountC : Nat.count (fun x => ∀ j, P10538908782234938534.f1 j ≠ x)
        (6 * k + 3) = 4 * k + 1 := by
      rw [hcount1]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P10538908782234938534.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hnth1_2 : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (4 * k + 2) = 6 * k + 4 := by
    intro k
    have hpC : ∀ j, P10538908782234938534.f1 j ≠ 6 * k + 4 :=
      (hp1_iff _).mpr ⟨by omega, by omega⟩
    have hcountC : Nat.count (fun x => ∀ j, P10538908782234938534.f1 j ≠ x)
        (6 * k + 4) = 4 * k + 2 := by
      rw [hcount1]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P10538908782234938534.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hnth1_3 : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (4 * k + 3) = 6 * k + 5 := by
    intro k
    have hpC : ∀ j, P10538908782234938534.f1 j ≠ 6 * k + 5 :=
      (hp1_iff _).mpr ⟨by omega, by omega⟩
    have hcountC : Nat.count (fun x => ∀ j, P10538908782234938534.f1 j ≠ x)
        (6 * k + 5) = 4 * k + 3 := by
      rw [hcount1]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P10538908782234938534.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hn0 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) 0 = 1 := by
    simpa using hnth1_0 0
  have hn1 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) 1 = 3 := by
    simpa using hnth1_1 0
  have hn2 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) 2 = 4 := by
    simpa using hnth1_2 0
  have hn3 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) 3 = 5 := by
    simpa using hnth1_3 0
  have hseed0 : P12400982931357912050.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P12400982931357912050.a] using h
  have hseed1 : P12400982931357912050.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P12400982931357912050.a] using h
  have hseed2 : P12400982931357912050.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P12400982931357912050.a] using h
  have hseed3 : P12400982931357912050.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P12400982931357912050.a] using h
  have hstep : ∀ m : ℕ, 4 ≤ m →
      P12400982931357912050.a m =
        2 * P12400982931357912050.a (m - 1) - 2 * P12400982931357912050.a (m - 2) +
          2 * P12400982931357912050.a (m - 3) - P12400982931357912050.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (n := m)
      (by simpa using hm)
    have h1 : m - 1 < m := by omega
    have h2 : m - 2 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simpa [P12400982931357912050.a, h1, h2, h3, h4] using h
  have Hb : ∀ m : ℕ,
      (Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) m : ℤ) =
        P12400982931357912050.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m IH =>
      by_cases hm4 : m < 4
      · interval_cases m <;>
          simp [hn0, hn1, hn2, hn3, hseed0, hseed1, hseed2, hseed3]
      · push_neg at hm4
        rw [hstep m hm4, ← IH (m - 1) (by omega), ← IH (m - 2) (by omega),
          ← IH (m - 3) (by omega), ← IH (m - 4) (by omega)]
        have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hcases with hr | hr | hr | hr
        · have e_m : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) m =
              6 * (m / 4) + 1 := by
            have hm_eq : m = 4 * (m / 4) := by omega
            nth_rewrite 1 [hm_eq]
            exact hnth1_0 _
          have e1 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 1) =
              6 * ((m / 4) - 1) + 5 := by
            rw [show m - 1 = 4 * ((m / 4) - 1) + 3 by omega]
            exact hnth1_3 _
          have e2 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 2) =
              6 * ((m / 4) - 1) + 4 := by
            rw [show m - 2 = 4 * ((m / 4) - 1) + 2 by omega]
            exact hnth1_2 _
          have e3 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 3) =
              6 * ((m / 4) - 1) + 3 := by
            rw [show m - 3 = 4 * ((m / 4) - 1) + 1 by omega]
            exact hnth1_1 _
          have e4 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 4) =
              6 * ((m / 4) - 1) + 1 := by
            rw [show m - 4 = 4 * ((m / 4) - 1) by omega]
            exact hnth1_0 _
          rw [e_m, e1, e2, e3, e4]
          omega
        · have e_m : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) m =
              6 * (m / 4) + 3 := by
            have hm_eq : m = 4 * (m / 4) + 1 := by omega
            nth_rewrite 1 [hm_eq]
            exact hnth1_1 _
          have e1 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 1) =
              6 * (m / 4) + 1 := by
            rw [show m - 1 = 4 * (m / 4) by omega]
            exact hnth1_0 _
          have e2 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 2) =
              6 * ((m / 4) - 1) + 5 := by
            rw [show m - 2 = 4 * ((m / 4) - 1) + 3 by omega]
            exact hnth1_3 _
          have e3 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 3) =
              6 * ((m / 4) - 1) + 4 := by
            rw [show m - 3 = 4 * ((m / 4) - 1) + 2 by omega]
            exact hnth1_2 _
          have e4 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 4) =
              6 * ((m / 4) - 1) + 3 := by
            rw [show m - 4 = 4 * ((m / 4) - 1) + 1 by omega]
            exact hnth1_1 _
          rw [e_m, e1, e2, e3, e4]
          omega
        · have e_m : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) m =
              6 * (m / 4) + 4 := by
            have hm_eq : m = 4 * (m / 4) + 2 := by omega
            nth_rewrite 1 [hm_eq]
            exact hnth1_2 _
          have e1 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 1) =
              6 * (m / 4) + 3 := by
            rw [show m - 1 = 4 * (m / 4) + 1 by omega]
            exact hnth1_1 _
          have e2 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 2) =
              6 * (m / 4) + 1 := by
            rw [show m - 2 = 4 * (m / 4) by omega]
            exact hnth1_0 _
          have e3 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 3) =
              6 * ((m / 4) - 1) + 5 := by
            rw [show m - 3 = 4 * ((m / 4) - 1) + 3 by omega]
            exact hnth1_3 _
          have e4 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 4) =
              6 * ((m / 4) - 1) + 4 := by
            rw [show m - 4 = 4 * ((m / 4) - 1) + 2 by omega]
            exact hnth1_2 _
          rw [e_m, e1, e2, e3, e4]
          omega
        · have e_m : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) m =
              6 * (m / 4) + 5 := by
            have hm_eq : m = 4 * (m / 4) + 3 := by omega
            nth_rewrite 1 [hm_eq]
            exact hnth1_3 _
          have e1 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 1) =
              6 * (m / 4) + 4 := by
            rw [show m - 1 = 4 * (m / 4) + 2 by omega]
            exact hnth1_2 _
          have e2 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 2) =
              6 * (m / 4) + 3 := by
            rw [show m - 2 = 4 * (m / 4) + 1 by omega]
            exact hnth1_1 _
          have e3 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 3) =
              6 * (m / 4) + 1 := by
            rw [show m - 3 = 4 * (m / 4) by omega]
            exact hnth1_0 _
          have e4 : Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) (m - 4) =
              6 * ((m / 4) - 1) + 5 := by
            rw [show m - 4 = 4 * ((m / 4) - 1) + 3 by omega]
            exact hnth1_3 _
          rw [e_m, e1, e2, e3, e4]
          omega
  have ha_eq : ∀ k : ℕ, P10538908782234938534.a k =
      Nat.nth (fun x => ∀ j, P10538908782234938534.f1 j ≠ x) k := by
    intro k
    simp only [P10538908782234938534.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hrhs : A047251 (n + 1) = P12400982931357912050.a n := by
    simp [A047251]
  rw [ha_eq n, hrhs]
  exact Hb n
