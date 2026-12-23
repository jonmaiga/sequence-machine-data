import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=3, a(1)=5` -/
theorem A047295.P18327031830516146456.correct : A047295.P18327031830516146456.Spec := by
  classical
  intro n
  have hf_rec : ∀ k : ℕ,
      A047295.P18327031830516146456.f1 (k + 2) =
        7 + A047295.P18327031830516146456.f1 k := by
    intro k
    have h := @SequenceMachineLib.rec_of_le ℕ _ [3, 5]
      (fun n f => 7 + f (n - 2)) (k + 2) (by norm_num)
    have hk : k < k + 2 := by omega
    simpa [A047295.P18327031830516146456.f1, hk] using h
  have hf0 : A047295.P18327031830516146456.f1 0 = 3 := by
    simp [A047295.P18327031830516146456.f1, SequenceMachineLib.rec_of_lt]
  have hf1s : A047295.P18327031830516146456.f1 1 = 5 := by
    simp [A047295.P18327031830516146456.f1, SequenceMachineLib.rec_of_lt]
  have hf_form : ∀ k : ℕ,
      A047295.P18327031830516146456.f1 (2 * k) = 3 + 7 * k ∧
        A047295.P18327031830516146456.f1 (2 * k + 1) = 5 + 7 * k := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_⟩ <;> simp [hf0, hf1s]
    | succ k ih =>
        constructor
        · have heq : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [heq, hf_rec (2 * k), ih.1]
          ring
        · have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
          rw [heq, hf_rec (2 * k + 1), ih.2]
          ring
  have hf_mem : ∀ x : ℕ,
      (∃ j, A047295.P18327031830516146456.f1 j = x) ↔
        x % 7 = 3 ∨ x % 7 = 5 := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      have hjcases : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hjcases with hjc | hjc
      · rw [hjc, (hf_form (j / 2)).1] at hj
        left
        omega
      · rw [hjc, (hf_form (j / 2)).2] at hj
        right
        omega
    · rintro (hx | hx)
      · refine ⟨2 * (x / 7), ?_⟩
        rw [(hf_form (x / 7)).1]
        omega
      · refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [(hf_form (x / 7)).2]
        omega
  have hP_iff : ∀ x : ℕ,
      (∀ j, A047295.P18327031830516146456.f1 j ≠ x) ↔
        ¬ (x % 7 = 3 ∨ x % 7 = 5) := by
    intro x
    constructor
    · intro h hx
      obtain ⟨j, hj⟩ := (hf_mem x).mpr hx
      exact h j hj
    · intro h j hj
      exact h ((hf_mem x).mp ⟨j, hj⟩)
  set g : ℕ → ℕ := fun n => n + 2 * (n / 5) + (n % 5) / 3 + (n % 5) / 4 with hg_def
  have hg_eq : ∀ n : ℕ, g n =
      7 * (n / 5) + (n % 5) + (n % 5) / 3 + (n % 5) / 4 := by
    intro n
    simp only [hg_def]
    omega
  have hg0 : g 0 = 0 := by
    rw [hg_eq]
  have hr5 : ∀ n : ℕ, n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    intro n
    have h := Nat.mod_lt n (show 0 < 5 by norm_num)
    omega
  have hgP : ∀ n : ℕ, ∀ j : ℕ,
      A047295.P18327031830516146456.f1 j ≠ g n := by
    intro n
    rw [hP_iff (g n), hg_eq n]
    rcases hr5 n with hr | hr | hr | hr | hr <;> rw [hr] <;> omega
  have hg_step : ∀ n : ℕ, g (n + 1) = g n + 1 ∨
      (g (n + 1) = g n + 2 ∧ ((g n + 1) % 7 = 3 ∨ (g n + 1) % 7 = 5)) := by
    intro n
    have hd5 : (n + 1) / 5 = n / 5 + (n % 5) / 4 := by omega
    have hm5 : (n + 1) % 5 = (n % 5 + 1) % 5 := by omega
    rw [hg_eq (n + 1), hg_eq n, hd5, hm5]
    rcases hr5 n with hr | hr | hr | hr | hr <;> rw [hr] <;> omega
  have hg_add5 : ∀ n : ℕ, g (n + 5) = g n + 7 := by
    intro n
    have hd5 : (n + 5) / 5 = n / 5 + 1 := by omega
    have hm5 : (n + 5) % 5 = n % 5 := by omega
    rw [hg_eq (n + 5), hg_eq n, hd5, hm5]
    ring
  have hg_rec_id : ∀ n : ℕ, 6 ≤ n →
      g n + g (n - 6) = g (n - 1) + g (n - 5) := by
    intro n hn
    have h1 : g n = g (n - 5) + 7 := by
      have h := hg_add5 (n - 5)
      rw [show n - 5 + 5 = n by omega] at h
      exact h
    have h2 : g (n - 1) = g (n - 6) + 7 := by
      have h := hg_add5 (n - 6)
      rw [show n - 6 + 5 = n - 1 by omega] at h
      exact h
    omega
  have hcount : ∀ n : ℕ,
      Nat.count (fun x => ∀ j, A047295.P18327031830516146456.f1 j ≠ x)
        (g n) = n := by
    intro n
    induction n with
    | zero => simp [hg0]
    | succ n ih =>
        rcases hg_step n with hdiff | ⟨hdiff, hmid⟩
        · simp [hdiff, Nat.count_succ, hgP n, ih]
        · have hnot : ¬ ∀ j, A047295.P18327031830516146456.f1 j ≠ g n + 1 := by
            intro hall
            exact (hP_iff (g n + 1)).mp hall hmid
          have hstep : g (n + 1) = (g n + 1) + 1 := by omega
          simp [hstep, Nat.count_succ, hnot, hgP n, ih]
  have hnth : Nat.nth
      (fun x => ∀ j, A047295.P18327031830516146456.f1 j ≠ x) n = g n := by
    have h2 : Nat.nth (fun x => ∀ j, A047295.P18327031830516146456.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, A047295.P18327031830516146456.f1 j ≠ x)
          (g n)) = g n :=
      Nat.nth_count (hgP n)
    rw [hcount n] at h2
    exact h2
  have hO0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hO1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hO0]
  have hO2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hO0, hO1]
  have hO3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hO0, hO1, hO2]
  have hO4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hO0, hO1, hO2, hO3]
  have hO5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hO0, hO1, hO2, hO3, hO4]
  have hO_rec : ∀ n : ℕ, 6 ≤ n →
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n =
        SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
        SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
        SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] n
      (by
        have hl : ([0, 1, 1, 2, 2, 1] : List ℤ).length = 6 := rfl
        rw [hl]
        omega)
      (by
        have hl : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
        rw [hl]
        omega)
    norm_num [Finset.sum_range_succ, List.getD] at h
    omega
  have hOg : ∀ m : ℕ,
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] m =
        (g m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        by_cases hm : m < 6
        · interval_cases m <;>
            simp only [hO0, hO1, hO2, hO3, hO4, hO5, hg_eq] <;> norm_num
        · have hm6 : 6 ≤ m := by omega
          rw [hO_rec m hm6, ih (m - 1) (by omega), ih (m - 5) (by omega),
            ih (m - 6) (by omega)]
          have hidZ : (g m : ℤ) + (g (m - 6) : ℤ) =
              (g (m - 1) : ℤ) + (g (m - 5) : ℤ) := by
            have hid := hg_rec_id m hm6
            exact_mod_cast hid
          linarith
  have ha_eq : A047295.P18327031830516146456.a n = g n := by
    simp only [A047295.P18327031830516146456.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha_eq]
  have hrhs : A047295 (n + 1) = (g n : ℤ) := by
    show A047295.P5352639374162182621.a n = (g n : ℤ)
    simp only [A047295.P5352639374162182621.a,
      SequenceMachineLib.memo_apply]
    exact hOg n
  rw [hrhs]
