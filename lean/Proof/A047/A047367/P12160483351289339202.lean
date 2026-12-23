import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=2, a(1)=6` -/
theorem A047367.P12160483351289339202.correct : A047367.P12160483351289339202.Spec := by
  classical
  have hf1_zero : P12160483351289339202.f1 0 = 2 := by
    have h0 := SequenceMachineLib.rec_of_lt ([2, 6] : List ℕ) (fun n f1 => 7 + f1 (n - 2)) (n := 0) (by simp)
    unfold P12160483351289339202.f1
    rw [h0]
    simp
  have hf1_one : P12160483351289339202.f1 1 = 6 := by
    have h1 := SequenceMachineLib.rec_of_lt ([2, 6] : List ℕ) (fun n f1 => 7 + f1 (n - 2)) (n := 1) (by simp)
    unfold P12160483351289339202.f1
    rw [h1]
    simp
  have hf1_step2 : ∀ n, P12160483351289339202.f1 (n + 2) = 7 + P12160483351289339202.f1 n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([2, 6] : List ℕ) (fun n f1 => 7 + f1 (n - 2)) (n := n + 2) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P12160483351289339202.f1
    rw [hrec]
    simp
  have hf_even : ∀ k, P12160483351289339202.f1 (k + k) = 2 + 7 * k := by
    intro k
    induction k with
    | zero => simp [hf1_zero]
    | succ k ih =>
      rw [show k + 1 + (k + 1) = (k + k) + 2 by ring, hf1_step2, ih]
      ring
  have hf_odd : ∀ k, P12160483351289339202.f1 (2 * k + 1) = 6 + 7 * k := by
    intro k
    induction k with
    | zero => simp [hf1_one]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hf1_step2, ih]
      ring
  have hf1_range : ∀ x, (∃ j, P12160483351289339202.f1 j = x) ↔ x % 7 = 2 ∨ x % 7 = 6 := by
    intro x
    constructor
    · rintro ⟨j, rfl⟩
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left
        rw [hf_even]
        omega
      · right
        rw [hf_odd]
        omega
    · intro hx
      rcases hx with hx | hx
      · refine ⟨(x / 7) + (x / 7), ?_⟩
        rw [hf_even]
        omega
      · refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [hf_odd]
        omega
  have hP_iff : ∀ x, (∀ j, P12160483351289339202.f1 j ≠ x) ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hmod
        obtain ⟨j, hj⟩ := (hf1_range x).mpr (Or.inl hmod)
        exact h j hj
      · intro hmod
        obtain ⟨j, hj⟩ := (hf1_range x).mpr (Or.inr hmod)
        exact h j hj
    · intro h j hj
      obtain (h2 | h6) := (hf1_range x).mp ⟨j, hj⟩
      · exact h.1 h2
      · exact h.2 h6
  have hcountPQ : ∀ M, Nat.count (fun x => ∀ j, P12160483351289339202.f1 j ≠ x) M = Nat.count (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : (∀ j, P12160483351289339202.f1 j ≠ M)
      · have h2 : M % 7 ≠ 2 ∧ M % 7 ≠ 6 := (hP_iff M).mp h
        simp [h, h2]
      · have h2 : ¬ (M % 7 ≠ 2 ∧ M % 7 ≠ 6) := fun hQ => h ((hP_iff M).mpr hQ)
        simp [h, h2]
  have hstep7 : ∀ M, Nat.count (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 7) = Nat.count (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M + 5 := by
    intro M
    have hmodcases : M % 7 = 0 ∨ M % 7 = 1 ∨ M % 7 = 2 ∨ M % 7 = 3 ∨ M % 7 = 4 ∨ M % 7 = 5 ∨ M % 7 = 6 := by omega
    rcases hmodcases with h | h | h | h | h | h | h
    · have h0 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := ⟨by omega, by omega⟩
      have h1 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 1) := ⟨by omega, by omega⟩
      have h2 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 2) := fun hQ => hQ.1 (by omega)
      have h3 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 3) := ⟨by omega, by omega⟩
      have h4 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 4) := ⟨by omega, by omega⟩
      have h5 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 5) := ⟨by omega, by omega⟩
      have h6 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 6) := fun hQ => hQ.2 (by omega)
      simp [Nat.count_succ, h0, h1, h2, h3, h4, h5, h6] <;> omega
    · have h0 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := ⟨by omega, by omega⟩
      have h1 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 1) := fun hQ => hQ.1 (by omega)
      have h2 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 2) := ⟨by omega, by omega⟩
      have h3 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 3) := ⟨by omega, by omega⟩
      have h4 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 4) := ⟨by omega, by omega⟩
      have h5 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 5) := fun hQ => hQ.2 (by omega)
      have h6 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 6) := ⟨by omega, by omega⟩
      simp [Nat.count_succ, h0, h1, h2, h3, h4, h5, h6] <;> omega
    · have h0 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := fun hQ => hQ.1 (by omega)
      have h1 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 1) := ⟨by omega, by omega⟩
      have h2 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 2) := ⟨by omega, by omega⟩
      have h3 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 3) := ⟨by omega, by omega⟩
      have h4 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 4) := fun hQ => hQ.2 (by omega)
      have h5 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 5) := ⟨by omega, by omega⟩
      have h6 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 6) := ⟨by omega, by omega⟩
      simp [Nat.count_succ, h0, h1, h2, h3, h4, h5, h6] <;> omega
    · have h0 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := ⟨by omega, by omega⟩
      have h1 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 1) := ⟨by omega, by omega⟩
      have h2 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 2) := ⟨by omega, by omega⟩
      have h3 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 3) := fun hQ => hQ.2 (by omega)
      have h4 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 4) := ⟨by omega, by omega⟩
      have h5 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 5) := ⟨by omega, by omega⟩
      have h6 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 6) := fun hQ => hQ.1 (by omega)
      simp [Nat.count_succ, h0, h1, h2, h3, h4, h5, h6] <;> omega
    · have h0 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := ⟨by omega, by omega⟩
      have h1 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 1) := ⟨by omega, by omega⟩
      have h2 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 2) := fun hQ => hQ.2 (by omega)
      have h3 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 3) := ⟨by omega, by omega⟩
      have h4 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 4) := ⟨by omega, by omega⟩
      have h5 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 5) := fun hQ => hQ.1 (by omega)
      have h6 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 6) := ⟨by omega, by omega⟩
      simp [Nat.count_succ, h0, h1, h2, h3, h4, h5, h6] <;> omega
    · have h0 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := ⟨by omega, by omega⟩
      have h1 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 1) := fun hQ => hQ.2 (by omega)
      have h2 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 2) := ⟨by omega, by omega⟩
      have h3 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 3) := ⟨by omega, by omega⟩
      have h4 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 4) := fun hQ => hQ.1 (by omega)
      have h5 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 5) := ⟨by omega, by omega⟩
      have h6 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 6) := ⟨by omega, by omega⟩
      simp [Nat.count_succ, h0, h1, h2, h3, h4, h5, h6] <;> omega
    · have h0 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) M := fun hQ => hQ.2 (by omega)
      have h1 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 1) := ⟨by omega, by omega⟩
      have h2 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 2) := ⟨by omega, by omega⟩
      have h3 : ¬ (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 3) := fun hQ => hQ.1 (by omega)
      have h4 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 4) := ⟨by omega, by omega⟩
      have h5 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 5) := ⟨by omega, by omega⟩
      have h6 : (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) (M + 6) := ⟨by omega, by omega⟩
      simp [Nat.count_succ, h0, h1, h2, h3, h4, h5, h6] <;> omega
  have hcount_form : ∀ q r, r < 5 → Nat.count (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) ((7 * (5 * q + r) + 1) / 5) = 5 * q + r := by
    intro q
    induction q with
    | zero =>
      intro r hr
      interval_cases r <;> decide
    | succ q ih =>
      intro r hr
      have hg : (7 * (5 * (q + 1) + r) + 1) / 5 = (7 * (5 * q + r) + 1) / 5 + 7 := by omega
      rw [hg, hstep7, ih r hr]
      ring
  have hcount_g : ∀ n, Nat.count (fun x => x % 7 ≠ 2 ∧ x % 7 ≠ 6) ((7 * n + 1) / 5) = n := by
    intro n
    have h := hcount_form (n / 5) (n % 5) (Nat.mod_lt n (by norm_num))
    have hn : 5 * (n / 5) + n % 5 = n := by omega
    rw [hn] at h
    exact h
  have hcountP_g : ∀ n, Nat.count (fun x => ∀ j, P12160483351289339202.f1 j ≠ x) ((7 * n + 1) / 5) = n := by
    intro n
    rw [hcountPQ, hcount_g]
  have hQ_g : ∀ n : ℕ, ((7 * n + 1) / 5) % 7 ≠ 2 ∧ ((7 * n + 1) / 5) % 7 ≠ 6 := by
    intro n
    obtain ⟨q, r, hn, hr⟩ : ∃ q r, n = 5 * q + r ∧ r < 5 := ⟨n / 5, n % 5, by omega, Nat.mod_lt n (by norm_num)⟩
    subst hn
    interval_cases r
    · have hg : (7 * (5 * q + 0) + 1) / 5 = 7 * q := by omega
      rw [hg]
      constructor <;> omega
    · have hg : (7 * (5 * q + 1) + 1) / 5 = 7 * q + 1 := by omega
      rw [hg]
      constructor <;> omega
    · have hg : (7 * (5 * q + 2) + 1) / 5 = 7 * q + 3 := by omega
      rw [hg]
      constructor <;> omega
    · have hg : (7 * (5 * q + 3) + 1) / 5 = 7 * q + 4 := by omega
      rw [hg]
      constructor <;> omega
    · have hg : (7 * (5 * q + 4) + 1) / 5 = 7 * q + 5 := by omega
      rw [hg]
      constructor <;> omega
  have hP_g : ∀ n, ∀ j, P12160483351289339202.f1 j ≠ (7 * n + 1) / 5 := fun n => (hP_iff _).mpr (hQ_g n)
  have hunb_lt : ∀ k, ∃ m, k < m ∧ (∀ j, P12160483351289339202.f1 j ≠ m) := by
    intro k
    refine ⟨7 * (k + 1), by omega, ?_⟩
    rw [hP_iff]
    omega
  have hsetinf : ({x | ∀ j, P12160483351289339202.f1 j ≠ x} : Set ℕ).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨m, hm_gt, hmP⟩ := hunb_lt a
    exact ⟨m, hmP, hm_gt⟩
  have hinf : Infinite {x // ∀ j, P12160483351289339202.f1 j ≠ x} := Set.infinite_coe_iff.mpr hsetinf
  haveI := hinf
  have hnth : ∀ n, Nat.nth (fun x => ∀ j, P12160483351289339202.f1 j ≠ x) n = (7 * n + 1) / 5 := by
    intro n
    have htmp : Nat.nth (fun x => ∀ j, P12160483351289339202.f1 j ≠ x) (Nat.count (fun x => ∀ j, P12160483351289339202.f1 j ≠ x) ((7 * n + 1) / 5)) = (7 * n + 1) / 5 := by
      first
        | simp [hP_g n]
        | exact Nat.nth_count (hP_g n)
        | exact Nat.nth_count hinf (hP_g n)
        | exact Nat.nth_count hsetinf (hP_g n)
        | exact Nat.nth_count_of_infinite hsetinf (hP_g n)
        | exact Nat.nth_count_of_infinite (hP_g n) hsetinf
        | simp [hsetinf, hP_g n]
    rw [hcountP_g n] at htmp
    exact htmp
  have ha : ∀ n, P12160483351289339202.a n = (7 * n + 1) / 5 := by
    intro n
    unfold P12160483351289339202.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  have hfloor : ∀ n : ℕ, ⌊(7 * (n : ℚ) + 1) / 5⌋ = (((7 * n + 1) / 5 : ℕ) : ℤ) := by
    intro n
    have hle : ((7 * n + 1) / 5) * 5 ≤ 7 * n + 1 := by omega
    have hlt : 7 * n + 1 < (((7 * n + 1) / 5) + 1) * 5 := by omega
    have hleQ : (((7 * n + 1) / 5 : ℕ) : ℚ) * 5 ≤ 7 * (n : ℚ) + 1 := by exact_mod_cast hle
    have hltQ : 7 * (n : ℚ) + 1 < ((((7 * n + 1) / 5 : ℕ) : ℚ) + 1) * 5 := by exact_mod_cast hlt
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · have h1 : (((7 * n + 1) / 5 : ℕ) : ℚ) ≤ (7 * (n : ℚ) + 1) / 5 := by linarith
      exact_mod_cast h1
    · have h2 : (7 * (n : ℚ) + 1) / 5 < (((7 * n + 1) / 5 : ℕ) : ℚ) + 1 := by linarith
      exact_mod_cast h2
  intro n
  rw [ha n]
  unfold A047367
  rw [show n + 1 - 1 = n by omega]
  unfold A047367.P229363764808022562.a
  simp only [SequenceMachineLib.memo_apply]
  rw [hfloor n]
