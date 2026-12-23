import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[(n+1)%2+3*n]` -/
theorem A047262.P9195913528649853891.correct : A047262.P9195913528649853891.Spec := by
  classical
  intro n
  have hf : ∀ j, A047262.P9195913528649853891.f1 j = (j + 1) % 2 + 3 * j := by
    intro j
    simp [A047262.P9195913528649853891.f1]
  have hiff : ∀ x : ℕ, (∀ j, A047262.P9195913528649853891.f1 j ≠ x) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · intro hmod
        apply hx (x / 3)
        rw [hf (x / 3)]
        omega
      · intro hmod
        apply hx (x / 3)
        rw [hf (x / 3)]
        omega
    · intro hx j hj
      rw [hf j] at hj
      have h1 := hx.1
      have h2 := hx.2
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, A047262.P9195913528649853891.f1 j ≠ x) m = m - 2 * (m / 6) - (m % 6) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hbad : m % 6 = 1 ∨ m % 6 = 3
      · have hp : ¬ (∀ j, A047262.P9195913528649853891.f1 j ≠ m) := by
          intro hpall
          have hne := (hiff m).mp hpall
          rcases hbad with h | h
          · exact hne.1 h
          · exact hne.2 h
        rw [if_neg hp]
        omega
      · push_neg at hbad
        have hp : ∀ j, A047262.P9195913528649853891.f1 j ≠ m := (hiff m).mpr hbad
        rw [if_pos hp]
        omega
  set g : ℕ → ℕ := fun k => 6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 4 else 5) with hg_def
  have hg_p : ∀ k, ∀ j, A047262.P9195913528649853891.f1 j ≠ g k := by
    intro k
    rw [hiff (g k)]
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
      have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
      omega
    rcases hr with hr | hr | hr | hr
    · have eg : g k = 6 * (k / 4) := by simp [hg_def, hr]
      rw [eg]
      omega
    · have eg : g k = 6 * (k / 4) + 2 := by simp [hg_def, hr]
      rw [eg]
      omega
    · have eg : g k = 6 * (k / 4) + 4 := by simp [hg_def, hr]
      rw [eg]
      omega
    · have eg : g k = 6 * (k / 4) + 5 := by simp [hg_def, hr]
      rw [eg]
      omega
  have hcount_g : ∀ k, Nat.count (fun x : ℕ => ∀ j, A047262.P9195913528649853891.f1 j ≠ x) (g k) = k := by
    intro k
    rw [hcount (g k)]
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
      have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
      omega
    rcases hr with hr | hr | hr | hr
    · have eg : g k = 6 * (k / 4) := by simp [hg_def, hr]
      rw [eg]
      omega
    · have eg : g k = 6 * (k / 4) + 2 := by simp [hg_def, hr]
      rw [eg]
      omega
    · have eg : g k = 6 * (k / 4) + 4 := by simp [hg_def, hr]
      rw [eg]
      omega
    · have eg : g k = 6 * (k / 4) + 5 := by simp [hg_def, hr]
      rw [eg]
      omega
  have ha_g : ∀ k, A047262.P9195913528649853891.a k = g k := by
    intro k
    have hnth : Nat.nth (fun x : ℕ => ∀ j, A047262.P9195913528649853891.f1 j ≠ x) k = g k := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j, A047262.P9195913528649853891.f1 j ≠ x) (hg_p k)
      rw [hcount_g k] at h
      exact h
    simp only [A047262.P9195913528649853891.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hg_shift : ∀ k, 4 ≤ k → g k = g (k - 4) + 6 := by
    intro k hk
    have hr4 : k % 4 = (k - 4) % 4 := by omega
    have hd4 : k / 4 = (k - 4) / 4 + 1 := by omega
    simp only [hg_def]
    rw [hr4, hd4]
    ring
  have hstep : ∀ k, 4 ≤ k → A047262.P17301446676815896594.a k = A047262.P17301446676815896594.a (k - 4) + 6 := by
    intro k hk
    have hle : ([0, 2, 4, 5] : List ℕ).length ≤ k := hk
    have hklt : k - 4 < k := by omega
    simp only [A047262.P17301446676815896594.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [hklt]
  have hpad : ∀ k, A047262.P17301446676815896594.a k = g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · have hlt : (0 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by simp
          simp only [A047262.P17301446676815896594.a]
          rw [SequenceMachineLib.rec_of_lt _ _ hlt]
          simp [hg_def]
        · have hlt : (1 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by simp
          simp only [A047262.P17301446676815896594.a]
          rw [SequenceMachineLib.rec_of_lt _ _ hlt]
          simp [hg_def]
        · have hlt : (2 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by simp
          simp only [A047262.P17301446676815896594.a]
          rw [SequenceMachineLib.rec_of_lt _ _ hlt]
          simp [hg_def]
        · have hlt : (3 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by simp
          simp only [A047262.P17301446676815896594.a]
          rw [SequenceMachineLib.rec_of_lt _ _ hlt]
          simp [hg_def]
      · have hk4 : 4 ≤ k := by omega
        rw [hstep k hk4, ih (k - 4) (by omega), hg_shift k hk4]
  have hRHS_g : ∀ k, A047262 (k + 1) = (g k : ℤ) := by
    intro k
    have h1 : A047262 (k + 1) = (A047262.P17301446676815896594.a k : ℤ) := by simp [A047262]
    rw [h1, hpad k]
  rw [ha_g n, hRHS_g n]
