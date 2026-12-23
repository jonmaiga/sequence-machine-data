import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=2, a(4)=1, a(5)=1` -/
theorem A047332.P12995304673266636828.correct : A047332.P12995304673266636828.Spec := by
  intro n
  have hf_rec : ∀ m, 6 ≤ m →
      P12995304673266636828.f1 m =
        P12995304673266636828.f1 (m - 5) ^ P12995304673266636828.f1 (m - 1) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 1, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := m) (by show 6 ≤ m; exact hm)
    have h1 : m - 5 < m := by omega
    have h2 : m - 1 < m := by omega
    simpa [P12995304673266636828.f1, h1, h2] using h
  have hg_rec : ∀ m, 5 ≤ m →
      A047332.P15799004001134296057.a m =
        A047332.P15799004001134296057.a (m - 5) + 7 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := m) (by show 5 ≤ m; exact hm)
    have h1 : m - 5 < m := by omega
    simpa [A047332.P15799004001134296057.a, h1] using h
  have hf0 : P12995304673266636828.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P12995304673266636828.f1] using h
  have hf1 : P12995304673266636828.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P12995304673266636828.f1] using h
  have hf2 : P12995304673266636828.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P12995304673266636828.f1] using h
  have hf3 : P12995304673266636828.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P12995304673266636828.f1] using h
  have hf4 : P12995304673266636828.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P12995304673266636828.f1] using h
  have hf5 : P12995304673266636828.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P12995304673266636828.f1] using h
  have hg0 : A047332.P15799004001134296057.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 0) (by norm_num)
    simpa [A047332.P15799004001134296057.a] using h
  have hg1 : A047332.P15799004001134296057.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 1) (by norm_num)
    simpa [A047332.P15799004001134296057.a] using h
  have hg2 : A047332.P15799004001134296057.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 2) (by norm_num)
    simpa [A047332.P15799004001134296057.a] using h
  have hg3 : A047332.P15799004001134296057.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 3) (by norm_num)
    simpa [A047332.P15799004001134296057.a] using h
  have hg4 : A047332.P15799004001134296057.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 4) (by norm_num)
    simpa [A047332.P15799004001134296057.a] using h
  have hg5 : A047332.P15799004001134296057.a 5 = 7 := by
    simpa [hg0] using hg_rec 5 (by norm_num)
  have hf_block : ∀ k,
      P12995304673266636828.f1 (5 * k + 1) = 2 ∧
      P12995304673266636828.f1 (5 * k + 2) = 1 ∧
      P12995304673266636828.f1 (5 * k + 3) = 2 ∧
      P12995304673266636828.f1 (5 * k + 4) = 1 ∧
      P12995304673266636828.f1 (5 * k + 5) = 1 := by
    intro k
    induction k with
    | zero => simp [hf1, hf2, hf3, hf4, hf5]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have s1 : P12995304673266636828.f1 (5 * k + 6) = 2 := by
        have h := hf_rec (5 * k + 6) (by omega)
        rw [show 5 * k + 6 - 5 = 5 * k + 1 by omega,
          show 5 * k + 6 - 1 = 5 * k + 5 by omega, h1, h5] at h
        simpa using h
      have s2 : P12995304673266636828.f1 (5 * k + 7) = 1 := by
        have h := hf_rec (5 * k + 7) (by omega)
        rw [show 5 * k + 7 - 5 = 5 * k + 2 by omega,
          show 5 * k + 7 - 1 = 5 * k + 6 by omega, h2, s1] at h
        simpa using h
      have s3 : P12995304673266636828.f1 (5 * k + 8) = 2 := by
        have h := hf_rec (5 * k + 8) (by omega)
        rw [show 5 * k + 8 - 5 = 5 * k + 3 by omega,
          show 5 * k + 8 - 1 = 5 * k + 7 by omega, h3, s2] at h
        simpa using h
      have s4 : P12995304673266636828.f1 (5 * k + 9) = 1 := by
        have h := hf_rec (5 * k + 9) (by omega)
        rw [show 5 * k + 9 - 5 = 5 * k + 4 by omega,
          show 5 * k + 9 - 1 = 5 * k + 8 by omega, h4, s3] at h
        simpa using h
      have s5 : P12995304673266636828.f1 (5 * k + 10) = 1 := by
        have h := hf_rec (5 * k + 10) (by omega)
        rw [show 5 * k + 10 - 5 = 5 * k + 5 by omega,
          show 5 * k + 10 - 1 = 5 * k + 9 by omega, h5, s4] at h
        simpa using h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show 5 * (k + 1) + 1 = 5 * k + 6 by omega]; exact s1
      · rw [show 5 * (k + 1) + 2 = 5 * k + 7 by omega]; exact s2
      · rw [show 5 * (k + 1) + 3 = 5 * k + 8 by omega]; exact s3
      · rw [show 5 * (k + 1) + 4 = 5 * k + 9 by omega]; exact s4
      · rw [show 5 * (k + 1) + 5 = 5 * k + 10 by omega]; exact s5
  have hg_block : ∀ k,
      A047332.P15799004001134296057.a (5 * k) = 7 * k ∧
      A047332.P15799004001134296057.a (5 * k + 1) = 7 * k + 2 ∧
      A047332.P15799004001134296057.a (5 * k + 2) = 7 * k + 3 ∧
      A047332.P15799004001134296057.a (5 * k + 3) = 7 * k + 5 ∧
      A047332.P15799004001134296057.a (5 * k + 4) = 7 * k + 6 ∧
      A047332.P15799004001134296057.a (5 * k + 5) = 7 * k + 7 := by
    intro k
    induction k with
    | zero => simp [hg0, hg1, hg2, hg3, hg4, hg5]
    | succ k ih =>
      obtain ⟨g0, g1, g2, g3, g4, g5⟩ := ih
      have s1 : A047332.P15799004001134296057.a (5 * k + 6) = 7 * (k + 1) + 2 := by
        have h := hg_rec (5 * k + 6) (by omega)
        rw [show 5 * k + 6 - 5 = 5 * k + 1 by omega, g1] at h
        rw [h]; omega
      have s2 : A047332.P15799004001134296057.a (5 * k + 7) = 7 * (k + 1) + 3 := by
        have h := hg_rec (5 * k + 7) (by omega)
        rw [show 5 * k + 7 - 5 = 5 * k + 2 by omega, g2] at h
        rw [h]; omega
      have s3 : A047332.P15799004001134296057.a (5 * k + 8) = 7 * (k + 1) + 5 := by
        have h := hg_rec (5 * k + 8) (by omega)
        rw [show 5 * k + 8 - 5 = 5 * k + 3 by omega, g3] at h
        rw [h]; omega
      have s4 : A047332.P15799004001134296057.a (5 * k + 9) = 7 * (k + 1) + 6 := by
        have h := hg_rec (5 * k + 9) (by omega)
        rw [show 5 * k + 9 - 5 = 5 * k + 4 by omega, g4] at h
        rw [h]; omega
      have s5 : A047332.P15799004001134296057.a (5 * k + 10) = 7 * (k + 1) + 7 := by
        have h := hg_rec (5 * k + 10) (by omega)
        rw [show 5 * k + 10 - 5 = 5 * k + 5 by omega, g5] at h
        rw [h]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 5 * (k + 1) = 5 * k + 5 by omega, g5]; omega
      · rw [show 5 * (k + 1) + 1 = 5 * k + 6 by omega]; exact s1
      · rw [show 5 * (k + 1) + 2 = 5 * k + 7 by omega]; exact s2
      · rw [show 5 * (k + 1) + 3 = 5 * k + 8 by omega]; exact s3
      · rw [show 5 * (k + 1) + 4 = 5 * k + 9 by omega]; exact s4
      · rw [show 5 * (k + 1) + 5 = 5 * k + 10 by omega]; exact s5
  have hdiff : ∀ m, P12995304673266636828.f1 (m + 1) +
      A047332.P15799004001134296057.a m =
      A047332.P15799004001134296057.a (m + 1) := by
    intro m
    obtain ⟨q, r, hr, hm⟩ : ∃ q r, r < 5 ∧ m = 5 * q + r :=
      ⟨m / 5, m % 5, Nat.mod_lt m (by norm_num), by omega⟩
    subst hm
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf_block q
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hg_block q
    interval_cases r
    · rw [show 5 * q + 0 + 1 = 5 * q + 1 by omega,
        show 5 * q + 0 = 5 * q by omega, h1, g0, g1]; omega
    · rw [show 5 * q + 1 + 1 = 5 * q + 2 by omega, h2, g1, g2]; omega
    · rw [show 5 * q + 2 + 1 = 5 * q + 3 by omega, h3, g2, g3]; omega
    · rw [show 5 * q + 3 + 1 = 5 * q + 4 by omega, h4, g3, g4]; omega
    · rw [show 5 * q + 4 + 1 = 5 * q + 5 by omega, h5, g4, g5]; omega
  have hsum : ∀ m, ∑ j ∈ Finset.range (m + 1), P12995304673266636828.f1 j =
      A047332.P15799004001134296057.a m := by
    intro m
    induction m with
    | zero => simp [hf0, hg0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hd := hdiff m
      omega
  simp [P12995304673266636828.a, A047332, SequenceMachineLib.memo_apply, hsum n]
