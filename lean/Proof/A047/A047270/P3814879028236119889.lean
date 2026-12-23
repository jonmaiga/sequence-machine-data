import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(2, n)+1]+n` -/
theorem A047270.P3814879028236119889.correct : A047270.P3814879028236119889.Spec := by
  set Pf : ℕ → Prop := fun j => ∀ l < j, P3814879028236119889.f1 l < P3814879028236119889.f1 j with hPf
  set B : ℕ → ℕ := P15727693448876190263.a with hBdef
  have hf : ∀ x, P3814879028236119889.f1 x = Nat.lor 2 x + 1 := by
    intro x
    simp [P3814879028236119889.f1]
  have he0 : ∀ k : ℕ, Nat.lor 2 (4 * k) = 4 * k + 2 := by
    intro k
    have h1 : (4 * k) / 2 = 2 * k := by omega
    have h2 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
    have h3 : (4 * k) / 2 / 2 = k := by omega
    have h4 : (4 * k + 2) / 2 / 2 = k := by omega
    have hmod1 : (4 * k) % 2 = 0 := by omega
    have hmod2 : (4 * k + 2) % 2 = 0 := by omega
    have hnorm : (4 * k / 2 + 1) / 2 = k := by omega
    have hnorm2 : (2 * k + 1) / 2 = k := by omega
    have hk2 : (2 * k) / 2 = k := by omega
    have ho1 : Odd (2 * k + 1) := ⟨k, by ring⟩
    have ho2 : ¬ Odd (2 * k) := by rintro ⟨m, hm⟩; omega
    have ho3 : ¬ Odd (4 * k) := by rintro ⟨m, hm⟩; omega
    have ho4 : ¬ Odd (4 * k + 2) := by rintro ⟨m, hm⟩; omega
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_lor, Nat.testBit_zero, ho3, ho4, hmod1, hmod2]
    | succ i =>
      cases i with
      | zero => simp [Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_zero, h1, h2, ho1, ho2]
      | succ i => simp [Nat.testBit_lor, Nat.testBit_succ, h3, h4, h1, h2, hnorm, hnorm2, hk2]
  have he1 : ∀ k : ℕ, Nat.lor 2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    have h1 : (4 * k + 1) / 2 = 2 * k := by omega
    have h2 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
    have h3 : (4 * k + 1) / 2 / 2 = k := by omega
    have h4 : (4 * k + 3) / 2 / 2 = k := by omega
    have hmod1 : (4 * k + 1) % 2 = 1 := by omega
    have hmod2 : (4 * k + 3) % 2 = 1 := by omega
    have hnorm : (4 * k / 2 + 1) / 2 = k := by omega
    have hnorm2 : (2 * k + 1) / 2 = k := by omega
    have hk2 : (2 * k) / 2 = k := by omega
    have ho1 : Odd (2 * k + 1) := ⟨k, by ring⟩
    have ho2 : ¬ Odd (2 * k) := by rintro ⟨m, hm⟩; omega
    have ho3 : Odd (4 * k + 1) := ⟨2 * k, by ring⟩
    have ho4 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 1)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_lor, Nat.testBit_zero, ho3, ho4, hmod1, hmod2]
    | succ i =>
      cases i with
      | zero => simp [Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_zero, h1, h2, ho1, ho2]
      | succ i => simp [Nat.testBit_lor, Nat.testBit_succ, h3, h4, h1, h2, hnorm, hnorm2, hk2]
  have he2 : ∀ k : ℕ, Nat.lor 2 (4 * k + 2) = 4 * k + 2 := by
    intro k
    have h1 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
    have h3 : (4 * k + 2) / 2 / 2 = k := by omega
    have hmod1 : (4 * k + 2) % 2 = 0 := by omega
    have hnorm : (4 * k / 2 + 1) / 2 = k := by omega
    have hnorm2 : (2 * k + 1) / 2 = k := by omega
    have hk2 : (2 * k) / 2 = k := by omega
    have ho1 : Odd (2 * k + 1) := ⟨k, by ring⟩
    have ho3 : ¬ Odd (4 * k + 2) := by rintro ⟨m, hm⟩; omega
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 2)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_lor, Nat.testBit_zero, ho3, hmod1]
    | succ i =>
      cases i with
      | zero => simp [Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_zero, h1, ho1]
      | succ i => simp [Nat.testBit_lor, Nat.testBit_succ, h3, h1, hnorm, hnorm2, hk2]
  have he3 : ∀ k : ℕ, Nat.lor 2 (4 * k + 3) = 4 * k + 3 := by
    intro k
    have h1 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
    have h3 : (4 * k + 3) / 2 / 2 = k := by omega
    have hmod1 : (4 * k + 3) % 2 = 1 := by omega
    have hnorm : (4 * k / 2 + 1) / 2 = k := by omega
    have hnorm2 : (2 * k + 1) / 2 = k := by omega
    have hk2 : (2 * k) / 2 = k := by omega
    have ho1 : Odd (2 * k + 1) := ⟨k, by ring⟩
    have ho3 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 3)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_lor, Nat.testBit_zero, ho3, hmod1]
    | succ i =>
      cases i with
      | zero => simp [Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_zero, h1, ho1]
      | succ i => simp [Nat.testBit_lor, Nat.testBit_succ, h3, h1, hnorm, hnorm2, hk2]
  have hp : ∀ j, Pf j ↔ j % 4 = 0 ∨ j % 4 = 1 := by
    intro j
    show (∀ l < j, P3814879028236119889.f1 l < P3814879028236119889.f1 j) ↔ _
    constructor
    · intro hj
      by_contra hcon
      have hne0 : ¬ j % 4 = 0 := fun h => hcon (Or.inl h)
      have hne1 : ¬ j % 4 = 1 := fun h => hcon (Or.inr h)
      rcases (show j % 4 = 2 ∨ j % 4 = 3 by omega) with hm | hm
      · obtain ⟨k, rfl⟩ : ∃ k, j = 4 * k + 2 := ⟨j / 4, by omega⟩
        have h1 := hj (4 * k + 1) (by omega)
        simp only [hf] at h1
        rw [he1 k, he2 k] at h1
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = 4 * k + 3 := ⟨j / 4, by omega⟩
        have h1 := hj (4 * k + 1) (by omega)
        simp only [hf] at h1
        rw [he1 k, he3 k] at h1
        omega
    · intro hj l hl
      rcases hj with hm | hm
      · obtain ⟨k, rfl⟩ : ∃ k, j = 4 * k := ⟨j / 4, by omega⟩
        obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ l = 4 * t + r := ⟨l / 4, l % 4, by omega, by omega⟩
        simp only [hf]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
        · rw [show 4 * t + 0 = 4 * t by ring, he0 t, he0 k]; omega
        · rw [he1 t, he0 k]; omega
        · rw [he2 t, he0 k]; omega
        · rw [he3 t, he0 k]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = 4 * k + 1 := ⟨j / 4, by omega⟩
        obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ l = 4 * t + r := ⟨l / 4, l % 4, by omega, by omega⟩
        simp only [hf]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
        · rw [show 4 * t + 0 = 4 * t by ring, he0 t, he1 k]; omega
        · rw [he1 t, he1 k]; omega
        · rw [he2 t, he1 k]; omega
        · rw [he3 t, he1 k]; omega
  have hp_true0 : ∀ k, Pf (4 * k) := fun k => (hp _).mpr (Or.inl (by omega))
  have hp_true1 : ∀ k, Pf (4 * k + 1) := fun k => (hp _).mpr (Or.inr (by omega))
  have hp_false2 : ∀ k, ¬ Pf (4 * k + 2) := by
    intro k hk
    have h := (hp _).mp hk
    rcases h with h | h <;> omega
  have hp_false3 : ∀ k, ¬ Pf (4 * k + 3) := by
    intro k hk
    have h := (hp _).mp hk
    rcases h with h | h <;> omega
  have hB0 : B 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [3, 5] (fun n a => a (n - 2) + 6) (n := 0) (by decide)
    simpa [hBdef, A047270.P15727693448876190263.a] using h
  have hB1 : B 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [3, 5] (fun n a => a (n - 2) + 6) (n := 1) (by decide)
    simpa [hBdef, A047270.P15727693448876190263.a] using h
  have hBstep : ∀ n, 2 ≤ n → B n = B (n - 2) + 6 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [3, 5] (fun n a => a (n - 2) + 6) (by simpa using hn)
    show SequenceMachineLib.rec [3, 5] (fun n a => a (n - 2) + 6) n =
      SequenceMachineLib.rec [3, 5] (fun n a => a (n - 2) + 6) (n - 2) + 6
    rw [h]
    simp [show n - 2 < n by omega]
  have hBform : ∀ k, B (2 * k) = 6 * k + 3 ∧ B (2 * k + 1) = 6 * k + 5 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · simpa using hB1
    | succ k ih =>
      constructor
      · show B (2 * k + 2) = 6 * (k + 1) + 3
        have hstep := hBstep (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 2 = 2 * k by omega] at hstep
        rw [hstep, ih.1] <;> ring
      · show B (2 * k + 3) = 6 * (k + 1) + 5
        have hstep := hBstep (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 2 = 2 * k + 1 by omega] at hstep
        rw [hstep, ih.2] <;> ring
  have hcount : ∀ k, Nat.count Pf (4 * k) = 2 * k ∧ Nat.count Pf (4 * k + 1) = 2 * k + 1 := by
    intro k
    induction k with
    | zero =>
      have hp0 : Pf 0 := (hp 0).mpr (Or.inl (by omega))
      constructor
      · simp
      · show Nat.count Pf 1 = 1
        rw [show (1 : ℕ) = 0 + 1 by rfl, Nat.count_succ, if_pos hp0]
        simp
    | succ k ih =>
      have hc2 : Nat.count Pf (4 * k + 2) = 2 * k + 2 := by
        rw [show 4 * k + 2 = (4 * k + 1) + 1 by ring, Nat.count_succ, if_pos (hp_true1 k), ih.2] <;> omega
      have hc3 : Nat.count Pf (4 * k + 3) = 2 * k + 2 := by
        rw [show 4 * k + 3 = (4 * k + 2) + 1 by ring, Nat.count_succ, if_neg (hp_false2 k), hc2] <;> omega
      have hc4 : Nat.count Pf (4 * k + 4) = 2 * k + 2 := by
        rw [show 4 * k + 4 = (4 * k + 3) + 1 by ring, Nat.count_succ, if_neg (hp_false3 k), hc3] <;> omega
      have hpf4 : Pf (4 * k + 4) := (hp (4 * k + 4)).mpr (Or.inl (by omega))
      have hc5 : Nat.count Pf (4 * k + 5) = 2 * k + 3 := by
        rw [show 4 * k + 5 = (4 * k + 4) + 1 by ring, Nat.count_succ, if_pos hpf4, hc4] <;> omega
      constructor
      · show Nat.count Pf (4 * k + 4) = 2 * (k + 1)
        rw [hc4] <;> ring
      · show Nat.count Pf (4 * k + 5) = 2 * (k + 1) + 1
        rw [hc5] <;> ring
  have key : ∀ n, P3814879028236119889.a n = B n := by
    intro n
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · have hnth : SequenceMachineLib.nth Pf (2 * k) = 4 * k := by
        rw [SequenceMachineLib.nth_eq, ← (hcount k).1]
        exact Nat.nth_count (hp_true0 k)
      have ha : P3814879028236119889.a (2 * k) = 6 * k + 3 := by
        show P3814879028236119889.f1 (SequenceMachineLib.nth Pf (2 * k)) + 2 * k = 6 * k + 3
        rw [hnth]
        simp only [hf]
        rw [he0 k] <;> ring
      rw [ha, (hBform k).1]
    · have hnth : SequenceMachineLib.nth Pf (2 * k + 1) = 4 * k + 1 := by
        rw [SequenceMachineLib.nth_eq, ← (hcount k).2]
        exact Nat.nth_count (hp_true1 k)
      have ha : P3814879028236119889.a (2 * k + 1) = 6 * k + 5 := by
        show P3814879028236119889.f1 (SequenceMachineLib.nth Pf (2 * k + 1)) + (2 * k + 1) = 6 * k + 5
        rw [hnth]
        simp only [hf]
        rw [he1 k] <;> ring
      rw [ha, (hBform k).2]
  intro n
  have hA : A047270 (n + 1) = (B n : ℤ) := by
    show ((B ((n + 1) - 1) : ℕ) : ℤ) = (B n : ℤ)
    simp
  rw [hA, key n]
