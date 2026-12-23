import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[or(1, 3*n), 2*n]` -/
theorem A047226.P4214663334804494815.correct : A047226.P4214663334804494815.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hf1 : ∀ j : ℕ, P4214663334804494815.f1 j = Nat.lor 1 (3 * j) := by
    intro j
    simp only [P4214663334804494815.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j : ℕ, P4214663334804494815.f2 j = 2 * j := by
    intro j
    simp only [P4214663334804494815.f2, SequenceMachineLib.memo_apply]
  have hf1_even : ∀ t : ℕ, P4214663334804494815.f1 (2 * t) = 6 * t + 1 := by
    intro t
    rw [hf1, hlor]
    have hmod : (3 * (2 * t)) % 2 = 0 := by omega
    rw [hmod]
    omega
  have hf1_odd : ∀ t : ℕ, P4214663334804494815.f1 (2 * t + 1) = 6 * t + 3 := by
    intro t
    rw [hf1, hlor]
    have hmod : (3 * (2 * t + 1)) % 2 = 1 := by omega
    rw [hmod]
    omega
  have hp_iff : ∀ x : ℕ,
      ((∃ j, P4214663334804494815.f1 j = x) ∨
        ∃ j, P4214663334804494815.f2 j = x) ↔ x % 6 ≠ 5 := by
    intro x
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · by_cases hj2 : j % 2 = 0
        · have hj_eq : j = 2 * (j / 2) := by omega
          have hf := hf1_even (j / 2)
          rw [← hj_eq] at hf
          rw [← hj, hf]
          omega
        · have hj_eq : j = 2 * (j / 2) + 1 := by omega
          have hf := hf1_odd (j / 2)
          rw [← hj_eq] at hf
          rw [← hj, hf]
          omega
      · rw [← hj, hf2]
        omega
    · intro hx
      have hcases : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨
          x % 6 = 4 := by
        have hlt : x % 6 < 6 := Nat.mod_lt x (by norm_num)
        omega
      rcases hcases with h | h | h | h | h
      · right
        refine ⟨x / 2, ?_⟩
        rw [hf2]
        omega
      · left
        refine ⟨2 * (x / 6), ?_⟩
        rw [hf1_even]
        omega
      · right
        refine ⟨x / 2, ?_⟩
        rw [hf2]
        omega
      · left
        refine ⟨2 * (x / 6) + 1, ?_⟩
        rw [hf1_odd]
        omega
      · right
        refine ⟨x / 2, ?_⟩
        rw [hf2]
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => (∃ j, P4214663334804494815.f1 j = x) ∨
        ∃ j, P4214663334804494815.f2 j = x) m = m - m / 6 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 5
      · have hpm : ¬ ((∃ j, P4214663334804494815.f1 j = m) ∨
            ∃ j, P4214663334804494815.f2 j = m) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        clear hpm
        omega
      · have hpm : (∃ j, P4214663334804494815.f1 j = m) ∨
            ∃ j, P4214663334804494815.f2 j = m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        clear hpm
        omega
  have hpC : (∃ j, P4214663334804494815.f1 j = n + n / 5) ∨
      ∃ j, P4214663334804494815.f2 j = n + n / 5 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => (∃ j, P4214663334804494815.f1 j = x) ∨
      ∃ j, P4214663334804494815.f2 j = x) (n + n / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => (∃ j, P4214663334804494815.f1 j = x) ∨
      ∃ j, P4214663334804494815.f2 j = x) n = n + n / 5 := by
    have h := Nat.nth_count (p := fun x =>
      (∃ j, P4214663334804494815.f1 j = x) ∨
        ∃ j, P4214663334804494815.f2 j = x) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P4214663334804494815.a k =
      Nat.nth (fun x => (∃ j, P4214663334804494815.f1 j = x) ∨
        ∃ j, P4214663334804494815.f2 j = x) k := by
    intro k
    simp only [P4214663334804494815.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hfloor : ⌊(6 * (n : ℚ)) / 5⌋ = ((n + n / 5 : ℕ) : ℤ) := by
    set q := n / 5 with hqdef
    set r := n % 5 with hrdef
    have hdecompN : n = 5 * q + r := by omega
    have hrlt : r < 5 := by omega
    have hdecompQ : (n : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hdecompN
    have hrltQ : (r : ℚ) < 5 := by exact_mod_cast hrlt
    have hr0Q : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hq0Q : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.zero_le q
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hrhs : A047226 (n + 1) = ⌊(6 * (n : ℚ)) / 5⌋ := rfl
  rw [ha_eq n, hnth, hrhs, hfloor]
