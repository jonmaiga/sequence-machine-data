import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(2, n)+1]+n` -/
theorem A047270.P14138069425920400110.correct : A047270.P14138069425920400110.Spec := by
  have htb_high : ∀ (k r i : ℕ), r < 4 → Nat.testBit (4 * k + r) (i + 2) = Nat.testBit k i := by
    intro k r i hr
    have hd : (4 * k + r) / 2 / 2 = k := by omega
    rw [show i + 2 = (i + 1) + 1 by omega, Nat.testBit_succ, Nat.testBit_succ, hd]
  have htb_zero : ∀ (k r : ℕ), r < 4 → Nat.testBit (4 * k + r) 0 = Nat.testBit r 0 := by
    intro k r hr
    have hm : (4 * k + r) % 2 = r % 2 := by omega
    rw [Nat.testBit_zero, Nat.testBit_zero]
    simp [Nat.bodd, hm]
  have htb_one : ∀ (k r : ℕ), r < 4 → Nat.testBit (4 * k + r) 1 = Nat.testBit r 1 := by
    intro k r hr
    have hm : ((4 * k + r) / 2) % 2 = (r / 2) % 2 := by omega
    show Nat.testBit (4 * k + r) (0 + 1) = Nat.testBit r (0 + 1)
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero]
    simp [Nat.bodd, hm]
  have ht2_zero : Nat.testBit 2 0 = false := by decide
  have ht2_one : Nat.testBit 2 1 = true := by decide
  have ht2_high : ∀ i : ℕ, Nat.testBit 2 (i + 2) = false := by
    intro i
    rw [show i + 2 = (i + 1) + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
    simp [Nat.testBit, Nat.bodd]
  have hxgen : ∀ (k r : ℕ), r < 4 → Nat.xor 2 (4 * k + r) = 4 * k + Nat.xor 2 r := by
    intro k r hr
    have hrxor : Nat.xor 2 r < 4 := by
      interval_cases r <;> decide
    have hrxor' : (2 : ℕ) ^^^ r < 4 := hrxor
    have e1 : Nat.xor 2 (4 * k + r) = (2 : ℕ) ^^^ (4 * k + r) := rfl
    have e2 : Nat.xor 2 r = (2 : ℕ) ^^^ r := rfl
    rw [e1, e2]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      show Nat.testBit ((2 : ℕ) ^^^ (4 * k + r)) 0 = Nat.testBit (4 * k + ((2 : ℕ) ^^^ r)) 0
      simp only [Nat.testBit_xor, ht2_zero, htb_zero k r hr, htb_zero k ((2 : ℕ) ^^^ r) hrxor', Bool.false_xor]
    | succ i =>
      cases i with
      | zero =>
        show Nat.testBit ((2 : ℕ) ^^^ (4 * k + r)) 1 = Nat.testBit (4 * k + ((2 : ℕ) ^^^ r)) 1
        simp only [Nat.testBit_xor, ht2_one, htb_one k r hr, htb_one k ((2 : ℕ) ^^^ r) hrxor']
      | succ i =>
        show Nat.testBit ((2 : ℕ) ^^^ (4 * k + r)) (i + 2) = Nat.testBit (4 * k + ((2 : ℕ) ^^^ r)) (i + 2)
        simp only [Nat.testBit_xor, ht2_high i, htb_high k r i hr, htb_high k ((2 : ℕ) ^^^ r) i hrxor', Bool.false_xor]
  have hx0 : ∀ k : ℕ, Nat.xor 2 (4 * k) = 4 * k + 2 := by
    intro k
    have h := hxgen k 0 (by omega)
    have e : Nat.xor 2 0 = 2 := by decide
    simp only [add_zero, e] at h
    exact h
  have hx1 : ∀ k : ℕ, Nat.xor 2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    have h := hxgen k 1 (by omega)
    have e : Nat.xor 2 1 = 3 := by decide
    simp only [e] at h
    exact h
  have hx2 : ∀ k : ℕ, Nat.xor 2 (4 * k + 2) = 4 * k := by
    intro k
    have h := hxgen k 2 (by omega)
    have e : Nat.xor 2 2 = 0 := by decide
    simp only [e] at h
    exact h
  have hx3 : ∀ k : ℕ, Nat.xor 2 (4 * k + 3) = 4 * k + 1 := by
    intro k
    have h := hxgen k 3 (by omega)
    have e : Nat.xor 2 3 = 1 := by decide
    simp only [e] at h
    exact h
  have hf0 : ∀ k : ℕ, P14138069425920400110.f1 (4 * k) = 4 * k + 3 := by
    intro k
    simp only [P14138069425920400110.f1, SequenceMachineLib.memo_apply, hx0 k] <;> omega
  have hf1 : ∀ k : ℕ, P14138069425920400110.f1 (4 * k + 1) = 4 * k + 4 := by
    intro k
    simp only [P14138069425920400110.f1, SequenceMachineLib.memo_apply, hx1 k] <;> omega
  have hf2 : ∀ k : ℕ, P14138069425920400110.f1 (4 * k + 2) = 4 * k + 1 := by
    intro k
    simp only [P14138069425920400110.f1, SequenceMachineLib.memo_apply, hx2 k] <;> omega
  have hf3 : ∀ k : ℕ, P14138069425920400110.f1 (4 * k + 3) = 4 * k + 2 := by
    intro k
    simp only [P14138069425920400110.f1, SequenceMachineLib.memo_apply, hx3 k] <;> omega
  have hrec0 : ∀ k : ℕ, ∀ l < 4 * k, P14138069425920400110.f1 l < P14138069425920400110.f1 (4 * k) := by
    intro k l hl
    rw [hf0 k]
    obtain ⟨t, r, hl_eq, hr⟩ : ∃ t r : ℕ, l = 4 * t + r ∧ r < 4 := ⟨l / 4, l % 4, by omega, by omega⟩
    subst hl_eq
    interval_cases r <;> simp only [add_zero, hf0, hf1, hf2, hf3] <;> omega
  have hrec1 : ∀ k : ℕ, ∀ l < 4 * k + 1, P14138069425920400110.f1 l < P14138069425920400110.f1 (4 * k + 1) := by
    intro k l hl
    rw [hf1 k]
    obtain ⟨t, r, hl_eq, hr⟩ : ∃ t r : ℕ, l = 4 * t + r ∧ r < 4 := ⟨l / 4, l % 4, by omega, by omega⟩
    subst hl_eq
    interval_cases r <;> simp only [add_zero, hf0, hf1, hf2, hf3] <;> omega
  have hP : ∀ j : ℕ, (∀ l < j, P14138069425920400110.f1 l < P14138069425920400110.f1 j) ↔ (j % 4 = 0 ∨ j % 4 = 1) := by
    intro j
    obtain ⟨k, r, hj_eq, hr⟩ : ∃ k r : ℕ, j = 4 * k + r ∧ r < 4 := ⟨j / 4, j % 4, by omega, by omega⟩
    subst hj_eq
    interval_cases r
    · simp only [add_zero]
      refine ⟨fun _ => Or.inl (by omega), fun _ => hrec0 k⟩
    · refine ⟨fun _ => Or.inr (by omega), fun _ => hrec1 k⟩
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (4 * k + 1) (by omega)
        rw [hf1 k, hf2 k] at hlt
        omega
      · intro hmod
        exfalso
        rcases hmod with h | h <;> omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (4 * k + 1) (by omega)
        rw [hf1 k, hf3 k] at hlt
        omega
      · intro hmod
        exfalso
        rcases hmod with h | h <;> omega
  have hP0 : ∀ k : ℕ, (4 * k) % 4 = 0 ∨ (4 * k) % 4 = 1 := fun k => Or.inl (by omega)
  have hP1 : ∀ k : ℕ, (4 * k + 1) % 4 = 0 ∨ (4 * k + 1) % 4 = 1 := fun k => Or.inr (by omega)
  have hP2not : ∀ k : ℕ, ¬ ((4 * k + 2) % 4 = 0 ∨ (4 * k + 2) % 4 = 1) := by
    intro k h
    rcases h with h | h <;> omega
  have hP3not : ∀ k : ℕ, ¬ ((4 * k + 3) % 4 = 0 ∨ (4 * k + 3) % 4 = 1) := by
    intro k h
    rcases h with h | h <;> omega
  have hcount0 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 := hP0 k
      have h1 := hP1 k
      have h2 := hP2not k
      have h3 := hP3not k
      rw [show 4 * (k + 1) = (4 * k + 3) + 1 by ring,
        show 4 * k + 3 = (4 * k + 2) + 1 by ring,
        show 4 * k + 2 = (4 * k + 1) + 1 by ring]
      simp [Nat.count_succ, ih, h0, h1, h2, h3] <;> omega
  have hcount1 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 1) = 2 * k + 1 := by
    intro k
    simp [Nat.count_succ, hcount0 k, hP0 k] <;> omega
  have hnth0 : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (2 * k) = 4 * k := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k)) = 4 * k := Nat.nth_count (hP0 k)
    rw [hcount0 k] at h
    exact h
  have hnth1 : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (2 * k + 1) = 4 * k + 1 := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (Nat.count (fun j : ℕ => j % 4 = 0 ∨ j % 4 = 1) (4 * k + 1)) = 4 * k + 1 := Nat.nth_count (hP1 k)
    rw [hcount1 k] at h
    exact h
  have hnth_rec0 : ∀ k : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P14138069425920400110.f1 l < P14138069425920400110.f1 j) (2 * k) = 4 * k := by
    intro k
    simp only [hP]
    exact hnth0 k
  have hnth_rec1 : ∀ k : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P14138069425920400110.f1 l < P14138069425920400110.f1 j) (2 * k + 1) = 4 * k + 1 := by
    intro k
    simp only [hP]
    exact hnth1 k
  have hB0 : P15727693448876190263.a 0 = 3 := by
    show SequenceMachineLib.rec ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) 0 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> simp
  have hB1 : P15727693448876190263.a 1 = 5 := by
    show SequenceMachineLib.rec ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) 1 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> simp
  have hBrec2 : ∀ n : ℕ, 2 ≤ n → P15727693448876190263.a n = P15727693448876190263.a (n - 2) + 6 := by
    intro n hn
    show SequenceMachineLib.rec ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) n = SequenceMachineLib.rec ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) (n - 2) + 6
    have hle : ([3, 5] : List ℕ).length ≤ n := by simpa using hn
    rw [SequenceMachineLib.rec_of_le [3, 5] _ hle]
    have hlt : n - 2 < n := by omega
    simp [hlt]
  have hBform : ∀ k : ℕ, P15727693448876190263.a (2 * k) = 6 * k + 3 ∧ P15727693448876190263.a (2 * k + 1) = 6 * k + 5 := by
    intro k
    induction k with
    | zero => constructor <;> simp [hB0, hB1]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      constructor
      · rw [hBrec2 (2 * (k + 1)) (by omega), show 2 * (k + 1) - 2 = 2 * k by omega, ih0]
        omega
      · rw [hBrec2 (2 * (k + 1) + 1) (by omega), show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, ih1]
        omega
  intro n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    have ha : P14138069425920400110.a (2 * k) = 6 * k + 3 := by
      simp only [P14138069425920400110.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth_rec0 k, hf0 k] <;> omega
    have hb := (hBform k).1
    rw [ha]
    simp only [A047270]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, hb]
  · have hn : n = 2 * k + 1 := hk
    subst hn
    have ha : P14138069425920400110.a (2 * k + 1) = 6 * k + 5 := by
      simp only [P14138069425920400110.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth_rec1 k, hf1 k] <;> omega
    have hb := (hBform k).2
    rw [ha]
    simp only [A047270]
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, hb]
