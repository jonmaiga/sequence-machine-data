import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, a(n-5))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=1, a(4)=1, a(5)=1` -/
theorem A047308.P7419422976465657438.correct : A047308.P7419422976465657438.Spec := by
  intro n
  have hgcd3 : Nat.gcd 3 3 = 3 := by decide
  have hgcd1 : Nat.gcd 3 1 = 1 := by decide
  have hf0 : P7419422976465657438.f1 0 = 0 := by
    unfold P7419422976465657438.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf1 : P7419422976465657438.f1 1 = 3 := by
    unfold P7419422976465657438.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf2 : P7419422976465657438.f1 2 = 1 := by
    unfold P7419422976465657438.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf3 : P7419422976465657438.f1 3 = 1 := by
    unfold P7419422976465657438.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf4 : P7419422976465657438.f1 4 = 1 := by
    unfold P7419422976465657438.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf5 : P7419422976465657438.f1 5 = 1 := by
    unfold P7419422976465657438.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf_step : ∀ m : ℕ, 6 ≤ m →
      P7419422976465657438.f1 m = Nat.gcd 3 (P7419422976465657438.f1 (m - 5)) := by
    intro m hm
    unfold P7419422976465657438.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    simp [show m - 5 < m by omega]
  have hf_block : ∀ k : ℕ,
      P7419422976465657438.f1 (5 * k + 1) = 3 ∧
      P7419422976465657438.f1 (5 * k + 2) = 1 ∧
      P7419422976465657438.f1 (5 * k + 3) = 1 ∧
      P7419422976465657438.f1 (5 * k + 4) = 1 ∧
      P7419422976465657438.f1 (5 * k + 5) = 1 := by
    intro k
    induction k with
    | zero => exact ⟨hf1, hf2, hf3, hf4, hf5⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h := hf_step (5 * (k + 1) + 1) (by omega)
        rw [show 5 * (k + 1) + 1 - 5 = 5 * k + 1 by omega, h1, hgcd3] at h
        exact h
      · have h := hf_step (5 * (k + 1) + 2) (by omega)
        rw [show 5 * (k + 1) + 2 - 5 = 5 * k + 2 by omega, h2, hgcd1] at h
        exact h
      · have h := hf_step (5 * (k + 1) + 3) (by omega)
        rw [show 5 * (k + 1) + 3 - 5 = 5 * k + 3 by omega, h3, hgcd1] at h
        exact h
      · have h := hf_step (5 * (k + 1) + 4) (by omega)
        rw [show 5 * (k + 1) + 4 - 5 = 5 * k + 4 by omega, h4, hgcd1] at h
        exact h
      · have h := hf_step (5 * (k + 1) + 5) (by omega)
        rw [show 5 * (k + 1) + 5 - 5 = 5 * k + 5 by omega, h5, hgcd1] at h
        exact h
  have ha0 : P7419422976465657438.a 0 = 0 := by
    simp [P7419422976465657438.a, SequenceMachineLib.memo_apply, hf0]
  have hsum_succ : ∀ m : ℕ, P7419422976465657438.a (m + 1) =
      P7419422976465657438.a m + P7419422976465657438.f1 (m + 1) := by
    intro m
    simp only [P7419422976465657438.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha1 : ∀ k : ℕ, P7419422976465657438.a (5 * k + 1) =
      (5 * k + 1) + 2 * (k + 1) := by
    intro k
    induction k with
    | zero =>
      have h := hsum_succ 0
      rw [ha0, hf1] at h
      simpa using h
    | succ k ih =>
      have hf6 : P7419422976465657438.f1 (5 * k + 6) = 3 := by
        have h := (hf_block (k + 1)).1
        rwa [show 5 * (k + 1) + 1 = 5 * k + 6 by omega] at h
      have step2 : P7419422976465657438.a (5 * k + 2) =
          P7419422976465657438.a (5 * k + 1) + 1 := by
        have h := hsum_succ (5 * k + 1)
        rw [show 5 * k + 1 + 1 = 5 * k + 2 by omega, (hf_block k).2.1] at h
        exact h
      have step3 : P7419422976465657438.a (5 * k + 3) =
          P7419422976465657438.a (5 * k + 2) + 1 := by
        have h := hsum_succ (5 * k + 2)
        rw [show 5 * k + 2 + 1 = 5 * k + 3 by omega, (hf_block k).2.2.1] at h
        exact h
      have step4 : P7419422976465657438.a (5 * k + 4) =
          P7419422976465657438.a (5 * k + 3) + 1 := by
        have h := hsum_succ (5 * k + 3)
        rw [show 5 * k + 3 + 1 = 5 * k + 4 by omega, (hf_block k).2.2.2.1] at h
        exact h
      have step5 : P7419422976465657438.a (5 * k + 5) =
          P7419422976465657438.a (5 * k + 4) + 1 := by
        have h := hsum_succ (5 * k + 4)
        rw [show 5 * k + 4 + 1 = 5 * k + 5 by omega, (hf_block k).2.2.2.2] at h
        exact h
      have step6 : P7419422976465657438.a (5 * k + 6) =
          P7419422976465657438.a (5 * k + 5) + 3 := by
        have h := hsum_succ (5 * k + 5)
        rw [show 5 * k + 5 + 1 = 5 * k + 6 by omega, hf6] at h
        exact h
      rw [show 5 * (k + 1) + 1 = 5 * k + 6 by omega, step6, step5, step4, step3, step2, ih]
      omega
  have ha2 : ∀ k : ℕ, P7419422976465657438.a (5 * k + 2) =
      (5 * k + 2) + 2 * (k + 1) := by
    intro k
    have h := hsum_succ (5 * k + 1)
    rw [show 5 * k + 1 + 1 = 5 * k + 2 by omega, (hf_block k).2.1, ha1 k] at h
    rw [h]
    omega
  have ha3 : ∀ k : ℕ, P7419422976465657438.a (5 * k + 3) =
      (5 * k + 3) + 2 * (k + 1) := by
    intro k
    have h := hsum_succ (5 * k + 2)
    rw [show 5 * k + 2 + 1 = 5 * k + 3 by omega, (hf_block k).2.2.1, ha2 k] at h
    rw [h]
    omega
  have ha4 : ∀ k : ℕ, P7419422976465657438.a (5 * k + 4) =
      (5 * k + 4) + 2 * (k + 1) := by
    intro k
    have h := hsum_succ (5 * k + 3)
    rw [show 5 * k + 3 + 1 = 5 * k + 4 by omega, (hf_block k).2.2.2.1, ha3 k] at h
    rw [h]
    omega
  have ha5 : ∀ k : ℕ, P7419422976465657438.a (5 * k + 5) =
      (5 * k + 5) + 2 * (k + 1) := by
    intro k
    have h := hsum_succ (5 * k + 4)
    rw [show 5 * k + 4 + 1 = 5 * k + 5 by omega, (hf_block k).2.2.2.2, ha4 k] at h
    rw [h]
    omega
  have hceil_pos : ∀ q r : ℕ, 0 < r → r ≤ 4 →
      ⌈(((5 * q + r : ℕ) : ℚ) / 5)⌉ = (q + 1 : ℤ) := by
    intro q r hr0 hr4
    have hr0' : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr0
    have hr4' : (r : ℚ) ≤ 4 := by exact_mod_cast hr4
    have hcast : (((5 * q + r : ℕ) : ℚ) / 5) = (q : ℚ) + (r : ℚ) / 5 := by
      push_cast
      ring
    rw [Int.ceil_eq_iff]
    constructor
    · rw [hcast]
      push_cast
      linarith
    · rw [hcast]
      push_cast
      linarith
  have hceil5 : ∀ k : ℕ, ⌈(((5 * k + 5 : ℕ) : ℚ) / 5)⌉ = ((k + 1 : ℕ) : ℤ) := by
    intro k
    have e : (((5 * k + 5 : ℕ) : ℚ) / 5) = ((k + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [e]
    simp
  have hRHS : A047308 (n + 1) = 2 * ⌈(n : ℚ) / 5⌉ + (n : ℤ) := by
    simp only [A047308, Nat.add_sub_cancel,
      A047308.P17500574212671478449.a, SequenceMachineLib.memo_apply]
  obtain ⟨q, r, hr_lt, hn⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · cases q with
    | zero =>
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      rw [hRHS, ha0]
      simp
    | succ k =>
      subst hn
      rw [hRHS, show 5 * (k + 1) + 0 = 5 * k + 5 by omega, ha5 k, hceil5 k]
      push_cast
      ring
  · subst hn
    rw [hRHS, ha1 q, hceil_pos q 1 (by norm_num) (by norm_num)]
    push_cast
    ring
  · subst hn
    rw [hRHS, ha2 q, hceil_pos q 2 (by norm_num) (by norm_num)]
    push_cast
    ring
  · subst hn
    rw [hRHS, ha3 q, hceil_pos q 3 (by norm_num) (by norm_num)]
    push_cast
    ring
  · subst hn
    rw [hRHS, ha4 q, hceil_pos q 4 (by norm_num) (by norm_num)]
    push_cast
    ring
