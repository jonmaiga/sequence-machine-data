import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047276(n+1)]` -/
theorem A047367.P14505808347989198672.correct : A047367.P14505808347989198672.Spec := by
  intro n
  classical
  have hB0 : A047276.P16660168488954150378.a 0 = 2 := by
    simp [A047276.P16660168488954150378.a, SequenceMachineLib.rec_of_lt]
  have hBsucc : ∀ k : ℕ, 1 ≤ k → A047276.P16660168488954150378.a k =
      7 * ((k : ℤ) + 1) - A047276.P16660168488954150378.a (k - 1) - 6 := by
    intro k hk
    have hle : ([2] : List ℤ).length ≤ k := by simpa using hk
    have hlt : k - 1 < k := by omega
    simp only [A047276.P16660168488954150378.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [hlt]
  have hpair : ∀ k : ℕ, A047276.P16660168488954150378.a (2 * k) =
        7 * (k : ℤ) + 2 ∧
      A047276.P16660168488954150378.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · have h := hBsucc 1 (by norm_num)
        simpa [hB0] using h
    | succ k ih =>
      have heven : A047276.P16660168488954150378.a (2 * k + 2) =
          7 * ((k : ℤ) + 1) + 2 := by
        have h := hBsucc (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih.2] at h
        push_cast at h
        omega
      have hodd : A047276.P16660168488954150378.a (2 * k + 3) =
          7 * ((k : ℤ) + 1) + 6 := by
        have h := hBsucc (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, heven] at h
        push_cast at h
        omega
      constructor
      · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
        push_cast
        exact heven
      · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
        push_cast
        exact hodd
  have hf : ∀ j : ℕ, A047367.P14505808347989198672.f1 j =
      A047276.P16660168488954150378.a j := by
    intro j
    simp [A047367.P14505808347989198672.f1, A047276]
  set p : ℕ → Prop := fun x => ∀ j,
    A047367.P14505808347989198672.f1 j ≠ (x : ℤ) with hpdef
  have hex : ∀ x : ℕ, (∃ j, A047367.P14505808347989198672.f1 j = (x : ℤ)) ↔
      x % 7 = 2 ∨ x % 7 = 6 := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      rw [hf j] at hj
      have hjc : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hjc with hjc | hjc
      · rw [hjc, (hpair (j / 2)).1] at hj
        left
        omega
      · rw [hjc, (hpair (j / 2)).2] at hj
        right
        omega
    · rintro (hx | hx)
      · refine ⟨2 * (x / 7), ?_⟩
        rw [hf, (hpair (x / 7)).1]
        have hxx : x = 7 * (x / 7) + 2 := by omega
        exact_mod_cast hxx.symm
      · refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [hf, (hpair (x / 7)).2]
        have hxx : x = 7 * (x / 7) + 6 := by omega
        exact_mod_cast hxx.symm
  have hpiff : ∀ x : ℕ, p x ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 6 := by
    intro x
    have hnot : p x ↔ ¬ ∃ j,
        A047367.P14505808347989198672.f1 j = (x : ℤ) := by
      simp [hpdef]
    rw [hnot, hex x]
    simp [not_or]
  have hcount7 : ∀ m : ℕ, Nat.count p (m + 7) = Nat.count p m + 5 := by
    intro m
    have step6 : Nat.count p (m + 7) =
        Nat.count p (m + 6) + (if p (m + 6) then 1 else 0) := Nat.count_succ p (m + 6)
    have step5 : Nat.count p (m + 6) =
        Nat.count p (m + 5) + (if p (m + 5) then 1 else 0) := Nat.count_succ p (m + 5)
    have step4 : Nat.count p (m + 5) =
        Nat.count p (m + 4) + (if p (m + 4) then 1 else 0) := Nat.count_succ p (m + 4)
    have step3 : Nat.count p (m + 4) =
        Nat.count p (m + 3) + (if p (m + 3) then 1 else 0) := Nat.count_succ p (m + 3)
    have step2 : Nat.count p (m + 3) =
        Nat.count p (m + 2) + (if p (m + 2) then 1 else 0) := Nat.count_succ p (m + 2)
    have step1 : Nat.count p (m + 2) =
        Nat.count p (m + 1) + (if p (m + 1) then 1 else 0) := Nat.count_succ p (m + 1)
    have step0 : Nat.count p (m + 1) =
        Nat.count p m + (if p m then 1 else 0) := Nat.count_succ p m
    rw [step6, step5, step4, step3, step2, step1, step0]
    generalize hrdef : m % 7 = r
    have hrlt : r < 7 := by omega
    have hmod : ∀ i : ℕ, (m + i) % 7 = (r + i) % 7 := by
      intro i
      omega
    simp only [hpiff, hmod, hrdef]
    interval_cases r <;> simp <;> omega
  have hc0 : Nat.count p 0 = 0 := by simp
  have hc1 : Nat.count p 1 = 1 := by
    rw [show Nat.count p 1 =
      Nat.count p 0 + (if p 0 then 1 else 0) from Nat.count_succ p 0, hc0]
    simp [hpiff]
  have hc2 : Nat.count p 2 = 2 := by
    rw [show Nat.count p 2 =
      Nat.count p 1 + (if p 1 then 1 else 0) from Nat.count_succ p 1, hc1]
    simp [hpiff]
  have hc3 : Nat.count p 3 = 2 := by
    rw [show Nat.count p 3 =
      Nat.count p 2 + (if p 2 then 1 else 0) from Nat.count_succ p 2, hc2]
    simp [hpiff]
  have hc4 : Nat.count p 4 = 3 := by
    rw [show Nat.count p 4 =
      Nat.count p 3 + (if p 3 then 1 else 0) from Nat.count_succ p 3, hc3]
    simp [hpiff]
  have hc5 : Nat.count p 5 = 4 := by
    rw [show Nat.count p 5 =
      Nat.count p 4 + (if p 4 then 1 else 0) from Nat.count_succ p 4, hc4]
    simp [hpiff]
  have hcount_block : ∀ k s : ℕ, Nat.count p (7 * k + s) =
      5 * k + Nat.count p s := by
    intro k s
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 7 * (k + 1) + s = (7 * k + s) + 7 by ring, hcount7, ih]
      omega
  have hcountm : Nat.count p ((7 * n + 1) / 5) = n := by
    have hdecomp : (7 * n + 1) / 5 =
        7 * (n / 5) + (7 * (n % 5) + 1) / 5 := by omega
    rw [hdecomp, hcount_block]
    have hr5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr5 with hr | hr | hr | hr | hr <;> rw [hr] <;>
      norm_num [hc0, hc1, hc2, hc3, hc4, hc5] <;> omega
  have hpm : p ((7 * n + 1) / 5) := by
    rw [hpiff]
    constructor <;> omega
  have hnth : Nat.nth p n = (7 * n + 1) / 5 := by
    have h := Nat.nth_count hpm
    rw [hcountm] at h
    exact h
  have hRHS : A047367 (n + 1) = (((7 * n + 1) / 5 : ℕ) : ℤ) := by
    simp only [A047367, A047367.P229363764808022562.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have h : ((7 * n + 1) / 5) * 5 ≤ 7 * n + 1 := by omega
      exact_mod_cast h
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have h : 7 * n + 1 < ((7 * n + 1) / 5 + 1) * 5 := by omega
      exact_mod_cast h
  have ha : A047367.P14505808347989198672.a n = Nat.nth p n := by
    simp only [A047367.P14505808347989198672.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hpdef]
  rw [ha, hnth, hRHS]
