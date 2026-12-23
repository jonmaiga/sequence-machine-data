import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[4^and(1, n)]+n]` -/
theorem A047363.P10575435431552133786.correct : A047363.P10575435431552133786.Spec := by
  classical
  intro n
  have hf2 : ∀ j : ℕ, A047363.P10575435431552133786.f2 j = 4 ^ (j % 2) := by
    intro j
    simp [A047363.P10575435431552133786.f2]
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), A047363.P10575435431552133786.f2 j) = 1 + 5 * (k / 2) + 4 * (k % 2) := by
    intro k
    induction k with
    | zero => simp [hf2]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, hf2 (k + 1)]
        have hc : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
        rcases hc with hc | hc
        · simp only [hc, pow_zero]
          omega
        · simp only [hc, pow_one]
          omega
  have hf1 : ∀ k : ℕ, A047363.P10575435431552133786.f1 k = (1 + 5 * (k / 2) + 4 * (k % 2)) + k := by
    intro k
    simp [A047363.P10575435431552133786.f1, hsum k]
  have hf1_even : ∀ t : ℕ, A047363.P10575435431552133786.f1 (2 * t) = 1 + 7 * t := by
    intro t
    have h1 : (2 * t) / 2 = t := by omega
    have h2 : (2 * t) % 2 = 0 := by omega
    rw [hf1 (2 * t), h1, h2]
    ring
  have hf1_odd : ∀ t : ℕ, A047363.P10575435431552133786.f1 (2 * t + 1) = 6 + 7 * t := by
    intro t
    have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1) % 2 = 1 := by omega
    rw [hf1 (2 * t + 1), h1, h2]
    ring
  have hC_of : ∀ q r : ℕ, r < 5 → (5 * q + r) + 2 * ((5 * q + r) / 5) + (((5 * q + r) % 5) + 4) / 5 = 7 * q + (r + (r + 4) / 5) := by
    intro q r hr
    have hd : (5 * q + r) / 5 = q := by omega
    have hm : (5 * q + r) % 5 = r := by omega
    rw [hd, hm]
    ring
  have hC_decomp : ∀ m : ℕ, ∃ q r : ℕ, r < 5 ∧ m = 5 * q + r ∧ m + 2 * (m / 5) + ((m % 5) + 4) / 5 = 7 * q + (r + (r + 4) / 5) := by
    intro m
    have hm_eq : 5 * (m / 5) + m % 5 = m := by omega
    refine ⟨m / 5, m % 5, Nat.mod_lt m (by norm_num), hm_eq.symm, ?_⟩
    have h := hC_of (m / 5) (m % 5) (Nat.mod_lt m (by norm_num))
    rw [hm_eq] at h
    exact h
  have hem_mod : ∀ m : ℕ, (m + 2 * (m / 5) + ((m % 5) + 4) / 5) % 7 ≠ 1 ∧ (m + 2 * (m / 5) + ((m % 5) + 4) / 5) % 7 ≠ 6 := by
    intro m
    obtain ⟨q, r, hr, hm, hceq⟩ := hC_decomp m
    interval_cases r <;> rw [hceq] <;> constructor <;> omega
  have hE5 : ∀ m : ℕ, (m + 5) + 2 * ((m + 5) / 5) + (((m + 5) % 5) + 4) / 5 = (m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 7 := by
    intro m
    obtain ⟨q, r, hr, hm, hceq⟩ := hC_decomp m
    have hnext : (m + 5) + 2 * ((m + 5) / 5) + (((m + 5) % 5) + 4) / 5 = 7 * (q + 1) + (r + (r + 4) / 5) := by
      have he : m + 5 = 5 * (q + 1) + r := by omega
      rw [he]
      exact hC_of (q + 1) r hr
    rw [hnext, hceq]
    ring
  have hmain_step : ∀ m : ℕ, ((m + 1) + 2 * ((m + 1) / 5) + (((m + 1) % 5) + 4) / 5 = (m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 1) ∨ (((m + 1) + 2 * ((m + 1) / 5) + (((m + 1) % 5) + 4) / 5 = (m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 2) ∧ (((m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 1) % 7 = 1 ∨ ((m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 1) % 7 = 6)) := by
    intro m
    obtain ⟨q, r, hr, hm, hceq⟩ := hC_decomp m
    interval_cases r
    · right
      have hnext : (m + 1) + 2 * ((m + 1) / 5) + (((m + 1) % 5) + 4) / 5 = 7 * q + 2 := by
        have he : m + 1 = 5 * q + 1 := by omega
        rw [he, hC_of q 1 (by norm_num)]
      rw [hnext, hceq]
      constructor
      · omega
      · left
        omega
    · left
      have hnext : (m + 1) + 2 * ((m + 1) / 5) + (((m + 1) % 5) + 4) / 5 = 7 * q + 3 := by
        have he : m + 1 = 5 * q + 2 := by omega
        rw [he, hC_of q 2 (by norm_num)]
      rw [hnext, hceq]
    · left
      have hnext : (m + 1) + 2 * ((m + 1) / 5) + (((m + 1) % 5) + 4) / 5 = 7 * q + 4 := by
        have he : m + 1 = 5 * q + 3 := by omega
        rw [he, hC_of q 3 (by norm_num)]
      rw [hnext, hceq]
    · left
      have hnext : (m + 1) + 2 * ((m + 1) / 5) + (((m + 1) % 5) + 4) / 5 = 7 * q + 5 := by
        have he : m + 1 = 5 * q + 4 := by omega
        rw [he, hC_of q 4 (by norm_num)]
      rw [hnext, hceq]
    · right
      have hnext : (m + 1) + 2 * ((m + 1) / 5) + (((m + 1) % 5) + 4) / 5 = 7 * q + 7 := by
        have he : m + 1 = 5 * (q + 1) + 0 := by omega
        rw [he, hC_of (q + 1) 0 (by norm_num)]
        omega
      rw [hnext, hceq]
      constructor
      · omega
      · right
        omega
  have hhit1 : ∀ x : ℕ, x % 7 = 1 → ∃ j : ℕ, A047363.P10575435431552133786.f1 j = x := by
    intro x hx
    refine ⟨2 * (x / 7), ?_⟩
    rw [hf1_even]
    omega
  have hhit6 : ∀ x : ℕ, x % 7 = 6 → ∃ j : ℕ, A047363.P10575435431552133786.f1 j = x := by
    intro x hx
    refine ⟨2 * (x / 7) + 1, ?_⟩
    rw [hf1_odd]
    omega
  have hP : ∀ m j : ℕ, A047363.P10575435431552133786.f1 j ≠ m + 2 * (m / 5) + ((m % 5) + 4) / 5 := by
    intro m j hj
    have hjpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hjpar with hp | hp
    · have hj_eq : j = 2 * (j / 2) := by omega
      rw [hj_eq, hf1_even] at hj
      have hmod : (m + 2 * (m / 5) + ((m % 5) + 4) / 5) % 7 = 1 := by
        have hcong := congrArg (fun y : ℕ => y % 7) hj
        have hleft : (1 + 7 * (j / 2)) % 7 = 1 := by omega
        rw [hleft] at hcong
        exact hcong.symm
      exact (hem_mod m).1 hmod
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      rw [hj_eq, hf1_odd] at hj
      have hmod : (m + 2 * (m / 5) + ((m % 5) + 4) / 5) % 7 = 6 := by
        have hcong := congrArg (fun y : ℕ => y % 7) hj
        have hleft : (6 + 7 * (j / 2)) % 7 = 6 := by omega
        rw [hleft] at hcong
        exact hcong.symm
      exact (hem_mod m).2 hmod
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, A047363.P10575435431552133786.f1 j ≠ x) (m + 2 * (m / 5) + ((m % 5) + 4) / 5) = m := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
        rcases hmain_step m with hstep | ⟨hstep, hres⟩
        · simp [hstep, Nat.count_succ, hP m, ih]
        · have hnot : ¬ ∀ j : ℕ, A047363.P10575435431552133786.f1 j ≠ (m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 1 := by
            intro hall
            rcases hres with hr | hr
            · obtain ⟨j, hj⟩ := hhit1 _ hr
              exact hall j hj
            · obtain ⟨j, hj⟩ := hhit6 _ hr
              exact hall j hj
          have h2eq : (m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 2 = ((m + 2 * (m / 5) + ((m % 5) + 4) / 5) + 1) + 1 := by omega
          simp [hstep, h2eq, Nat.count_succ, hnot, hP m, ih]
  have hnth : A047363.P10575435431552133786.a n = n + 2 * (n / 5) + ((n % 5) + 4) / 5 := by
    have h2 : Nat.nth (fun x => ∀ j, A047363.P10575435431552133786.f1 j ≠ x) (Nat.count (fun x => ∀ j, A047363.P10575435431552133786.f1 j ≠ x) (n + 2 * (n / 5) + ((n % 5) + 4) / 5)) = n + 2 * (n / 5) + ((n % 5) + 4) / 5 :=
      Nat.nth_count (hP n)
    rw [hcount n] at h2
    have h1 : A047363.P10575435431552133786.a n = Nat.nth (fun x => ∀ j, A047363.P10575435431552133786.f1 j ≠ x) n := by
      simp [A047363.P10575435431552133786.a, SequenceMachineLib.nth_eq]
    rw [h1]
    exact h2
  have hbrec : ∀ k : ℕ, A047363.P7486090247302327639.a k = ((k + 2 * (k / 5) + ((k % 5) + 4) / 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        by_cases hk : k < 6
        · interval_cases k <;> simp [A047363.P7486090247302327639.a, SequenceMachineLib.rec_of_lt]
        · have hk6 : 6 ≤ k := by omega
          have hle : ([0, 2, 3, 4, 5, 7] : List ℤ).length ≤ k := by simpa using hk6
          have hrec := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) k hle
          have hstep_eq : A047363.P7486090247302327639.a k = A047363.P7486090247302327639.a (k - 1) + A047363.P7486090247302327639.a (k - 5) - A047363.P7486090247302327639.a (k - 6) := by
            have h1 : k - 1 < k := by omega
            have h5 : k - 5 < k := by omega
            have h6 : k - 6 < k := by omega
            simpa [A047363.P7486090247302327639.a, h1, h5, h6] using hrec
          rw [hstep_eq, ih (k - 1) (by omega), ih (k - 5) (by omega), ih (k - 6) (by omega)]
          have hp1 : (((k - 6) + 2 * ((k - 6) / 5) + (((k - 6) % 5) + 4) / 5 : ℕ) : ℤ) + 7 = (((k - 1) + 2 * ((k - 1) / 5) + (((k - 1) % 5) + 4) / 5 : ℕ) : ℤ) := by
            have hper := hE5 (k - 6)
            have harg : k - 6 + 5 = k - 1 := by omega
            rw [harg] at hper
            exact_mod_cast hper.symm
          have hp2 : ((k + 2 * (k / 5) + ((k % 5) + 4) / 5 : ℕ) : ℤ) = (((k - 5) + 2 * ((k - 5) / 5) + (((k - 5) % 5) + 4) / 5 : ℕ) : ℤ) + 7 := by
            have hper := hE5 (k - 5)
            have harg : k - 5 + 5 = k := by omega
            rw [harg] at hper
            exact_mod_cast hper
          omega
  have hrhs : A047363 (n + 1) = ((n + 2 * (n / 5) + ((n % 5) + 4) / 5 : ℕ) : ℤ) := by
    show A047363.P7486090247302327639.a ((n + 1) - 1) = ((n + 2 * (n / 5) + ((n % 5) + 4) / 5 : ℕ) : ℤ)
    rw [Nat.add_sub_cancel]
    exact hbrec n
  rw [hrhs, hnth]
