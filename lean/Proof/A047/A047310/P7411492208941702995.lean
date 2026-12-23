import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A017041(n), A047299(n+1)]` -/
theorem A047310.P7411492208941702995.correct : A047310.P7411492208941702995.Spec := by
  intro n
  classical
  have hmod : (n + (n + 4) / 6) % 7 ≠ 2 := by omega
  have hcntarith : (n + (n + 4) / 6) - ((n + (n + 4) / 6) + 4) / 7 = n := by omega
  have hfloor : ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ = (((n + 4) / 6 : ℕ) : ℤ) - 1 := by
    set m := (n + 4) / 6 with hm
    have h1 : 6 * m ≤ n + 4 := by omega
    have h2 : n + 4 < 6 * (m + 1) := by omega
    have h1q : (6 : ℚ) * (m : ℚ) ≤ (n : ℚ) + 4 := by exact_mod_cast h1
    have h2q : (n : ℚ) + 4 < 6 * ((m : ℚ) + 1) := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf1 : ∀ j : ℕ, P7411492208941702995.f1 j = 7 * (j : ℤ) + 5 := by
    intro j
    simp only [P7411492208941702995.f1, A017041, A017041.P2403978402019689245.a, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hf2raw : ∀ j : ℕ, P7411492208941702995.f2 j = ⌊((7 * (j : ℚ) + 2) / 5)⌋ := by
    intro j
    simp only [P7411492208941702995.f2, A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    congr 1
    push_cast
    ring
  have hf2_iff : ∀ j x : ℕ, P7411492208941702995.f2 j = (x : ℤ) ↔ 5 * (x : ℤ) ≤ 7 * (j : ℤ) + 2 ∧ 7 * (j : ℤ) + 2 < 5 * (x : ℤ) + 5 := by
    intro j x
    rw [hf2raw j, Int.floor_eq_iff]
    push_cast
    constructor
    · intro h
      have h1 : (5 : ℚ) * (x : ℚ) ≤ 7 * (j : ℚ) + 2 := by linarith [h.1]
      have h2 : 7 * (j : ℚ) + 2 < 5 * (x : ℚ) + 5 := by linarith [h.2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · intro h
      have h1 : (5 : ℚ) * (x : ℚ) ≤ 7 * (j : ℚ) + 2 := by exact_mod_cast h.1
      have h2 : 7 * (j : ℚ) + 2 < 5 * (x : ℚ) + 5 := by exact_mod_cast h.2
      constructor <;> linarith
  have hpred : ∀ x : ℕ, ((∃ j, P7411492208941702995.f1 j = (x : ℤ)) ∨ ∃ j, P7411492208941702995.f2 j = (x : ℤ)) ↔ x % 7 ≠ 2 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1] at hj
        clear hf1 hf2raw hf2_iff
        omega
      · rw [hf2_iff] at hj
        clear hf1 hf2raw hf2_iff
        omega
    · intro hx
      have hr : x % 7 < 7 := Nat.mod_lt _ (by norm_num)
      have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h
      · right
        refine ⟨5 * (x / 7), ?_⟩
        rw [hf2_iff]
        clear hf1 hf2raw hf2_iff
        constructor <;> omega
      · right
        refine ⟨5 * (x / 7) + 1, ?_⟩
        rw [hf2_iff]
        clear hf1 hf2raw hf2_iff
        constructor <;> omega
      · right
        refine ⟨5 * (x / 7) + 2, ?_⟩
        rw [hf2_iff]
        clear hf1 hf2raw hf2_iff
        constructor <;> omega
      · right
        refine ⟨5 * (x / 7) + 3, ?_⟩
        rw [hf2_iff]
        clear hf1 hf2raw hf2_iff
        constructor <;> omega
      · left
        refine ⟨x / 7, ?_⟩
        rw [hf1]
        clear hf1 hf2raw hf2_iff
        omega
      · right
        refine ⟨5 * (x / 7) + 4, ?_⟩
        rw [hf2_iff]
        clear hf1 hf2raw hf2_iff
        constructor <;> omega
  have hcount : ∀ y : ℕ, Nat.count (fun x : ℕ => (∃ j, P7411492208941702995.f1 j = (x : ℤ)) ∨ ∃ j, P7411492208941702995.f2 j = (x : ℤ)) y = y - (y + 4) / 7 := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
      simp only [Nat.count_succ, ih]
      split_ifs with hp
      · have hy2 : y % 7 ≠ 2 := (hpred y).mp hp
        clear hp ih hpred hf1 hf2raw hf2_iff
        omega
      · have hy2 : y % 7 = 2 := by
          by_contra hcon
          exact hp ((hpred y).mpr hcon)
        clear hp ih hpred hf1 hf2raw hf2_iff
        omega
  have hpy : (∃ j, P7411492208941702995.f1 j = ((n + (n + 4) / 6 : ℕ) : ℤ)) ∨ ∃ j, P7411492208941702995.f2 j = ((n + (n + 4) / 6 : ℕ) : ℤ) := (hpred (n + (n + 4) / 6)).mpr hmod
  have hcountn : Nat.count (fun x : ℕ => (∃ j, P7411492208941702995.f1 j = (x : ℤ)) ∨ ∃ j, P7411492208941702995.f2 j = (x : ℤ)) (n + (n + 4) / 6) = n := by
    rw [hcount]
    exact hcntarith
  have hnth : Nat.nth (fun x : ℕ => (∃ j, P7411492208941702995.f1 j = (x : ℤ)) ∨ ∃ j, P7411492208941702995.f2 j = (x : ℤ)) n = n + (n + 4) / 6 := by
    have hnt := Nat.nth_count (p := fun x : ℕ => (∃ j, P7411492208941702995.f1 j = (x : ℤ)) ∨ ∃ j, P7411492208941702995.f2 j = (x : ℤ)) hpy
    rw [hcountn] at hnt
    exact hnt
  have hRHS : A047310 (n + 1) = (n : ℤ) + 1 + ⌊(((n : ℤ) - 2 : ℚ) / 6)⌋ := by
    simp [A047310, A047310.P10678796183830068591.a]
  simp only [P7411492208941702995.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnth, hRHS, hfloor]
  push_cast
  ring
