import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-1)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=3` -/
theorem A047380.P155914408480860189.correct : A047380.P155914408480860189.Spec := by
  have hf0 : P155914408480860189.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 0) (by decide)
    simpa [P155914408480860189.f1] using h
  have hf1 : P155914408480860189.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 1) (by decide)
    simpa [P155914408480860189.f1] using h
  have hf2 : P155914408480860189.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 2) (by decide)
    simpa [P155914408480860189.f1] using h
  have hf3 : P155914408480860189.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 3) (by decide)
    simpa [P155914408480860189.f1] using h
  have hf4 : P155914408480860189.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4) (by decide)
    simpa [P155914408480860189.f1] using h
  have hf_block : ∀ m : ℕ, P155914408480860189.f1 (4 * m + 1) = 1 ∧ P155914408480860189.f1 (4 * m + 2) = 2 ∧ P155914408480860189.f1 (4 * m + 3) = 1 ∧ P155914408480860189.f1 (4 * m + 4) = 3 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hf1
      · simpa using hf2
      · simpa using hf3
      · simpa using hf4
    | succ m IH =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := IH
      have step5 : P155914408480860189.f1 (4 * m + 5) = P155914408480860189.f1 (4 * m + 1) ^ P155914408480860189.f1 (4 * m + 4) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4 * m + 5) (by show (5 : ℕ) ≤ 4 * m + 5; omega)
        have e4 : 4 * m + 5 - 4 = 4 * m + 1 := by omega
        have e1 : 4 * m + 5 - 1 = 4 * m + 4 := by omega
        have lt1 : 4 * m + 1 < 4 * m + 5 := by omega
        have lt2 : 4 * m + 4 < 4 * m + 5 := by omega
        simpa [P155914408480860189.f1, e4, e1, lt1, lt2] using h
      have step6 : P155914408480860189.f1 (4 * m + 6) = P155914408480860189.f1 (4 * m + 2) ^ P155914408480860189.f1 (4 * m + 5) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4 * m + 6) (by show (5 : ℕ) ≤ 4 * m + 6; omega)
        have e4 : 4 * m + 6 - 4 = 4 * m + 2 := by omega
        have e1 : 4 * m + 6 - 1 = 4 * m + 5 := by omega
        have lt1 : 4 * m + 2 < 4 * m + 6 := by omega
        have lt2 : 4 * m + 5 < 4 * m + 6 := by omega
        simpa [P155914408480860189.f1, e4, e1, lt1, lt2] using h
      have step7 : P155914408480860189.f1 (4 * m + 7) = P155914408480860189.f1 (4 * m + 3) ^ P155914408480860189.f1 (4 * m + 6) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4 * m + 7) (by show (5 : ℕ) ≤ 4 * m + 7; omega)
        have e4 : 4 * m + 7 - 4 = 4 * m + 3 := by omega
        have e1 : 4 * m + 7 - 1 = 4 * m + 6 := by omega
        have lt1 : 4 * m + 3 < 4 * m + 7 := by omega
        have lt2 : 4 * m + 6 < 4 * m + 7 := by omega
        simpa [P155914408480860189.f1, e4, e1, lt1, lt2] using h
      have step8 : P155914408480860189.f1 (4 * m + 8) = P155914408480860189.f1 (4 * m + 4) ^ P155914408480860189.f1 (4 * m + 7) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4 * m + 8) (by show (5 : ℕ) ≤ 4 * m + 8; omega)
        have e4 : 4 * m + 8 - 4 = 4 * m + 4 := by omega
        have e1 : 4 * m + 8 - 1 = 4 * m + 7 := by omega
        have lt1 : 4 * m + 4 < 4 * m + 8 := by omega
        have lt2 : 4 * m + 7 < 4 * m + 8 := by omega
        simpa [P155914408480860189.f1, e4, e1, lt1, lt2] using h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [show 4 * (m + 1) + 1 = 4 * m + 5 by ring, step5, ih1, ih4]
      · simp [show 4 * (m + 1) + 2 = 4 * m + 6 by ring, step6, ih2, step5, ih1, ih4]
      · simp [show 4 * (m + 1) + 3 = 4 * m + 7 by ring, step7, ih3, step6, ih2, step5, ih1, ih4]
      · simp [show 4 * (m + 1) + 4 = 4 * m + 8 by ring, step8, ih4, step7, ih3, step6, ih2, step5, ih1]
  have hb0 : A047380.P303040601324258645.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb1 : A047380.P303040601324258645.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb2 : A047380.P303040601324258645.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb3 : A047380.P303040601324258645.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb4 : A047380.P303040601324258645.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047380.P303040601324258645.a] using h
  have hb_block : ∀ m : ℕ, A047380.P303040601324258645.a (4 * m) = 7 * (m : ℤ) + 1 ∧ A047380.P303040601324258645.a (4 * m + 1) = 7 * (m : ℤ) + 2 ∧ A047380.P303040601324258645.a (4 * m + 2) = 7 * (m : ℤ) + 4 ∧ A047380.P303040601324258645.a (4 * m + 3) = 7 * (m : ℤ) + 5 ∧ A047380.P303040601324258645.a (4 * m + 4) = 7 * (m : ℤ) + 8 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa using hb0
      · simpa using hb1
      · simpa using hb2
      · simpa using hb3
      · simpa using hb4
    | succ m IH =>
      obtain ⟨ih0, ih1, ih2, ih3, ih4⟩ := IH
      have step5 : A047380.P303040601324258645.a (4 * m + 5) = A047380.P303040601324258645.a (4 * m + 4) + A047380.P303040601324258645.a (4 * m + 1) - A047380.P303040601324258645.a (4 * m) := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4 * m + 5) (by show (5 : ℕ) ≤ 4 * m + 5; omega)
        have e1 : 4 * m + 5 - 1 = 4 * m + 4 := by omega
        have e4 : 4 * m + 5 - 4 = 4 * m + 1 := by omega
        have e5 : 4 * m + 5 - 5 = 4 * m := by omega
        have lt1 : 4 * m + 4 < 4 * m + 5 := by omega
        have lt4 : 4 * m + 1 < 4 * m + 5 := by omega
        have lt5 : 4 * m < 4 * m + 5 := by omega
        simpa [A047380.P303040601324258645.a, e1, e4, e5, lt1, lt4, lt5] using h
      have step6 : A047380.P303040601324258645.a (4 * m + 6) = A047380.P303040601324258645.a (4 * m + 5) + A047380.P303040601324258645.a (4 * m + 2) - A047380.P303040601324258645.a (4 * m + 1) := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4 * m + 6) (by show (5 : ℕ) ≤ 4 * m + 6; omega)
        have e1 : 4 * m + 6 - 1 = 4 * m + 5 := by omega
        have e4 : 4 * m + 6 - 4 = 4 * m + 2 := by omega
        have e5 : 4 * m + 6 - 5 = 4 * m + 1 := by omega
        have lt1 : 4 * m + 5 < 4 * m + 6 := by omega
        have lt4 : 4 * m + 2 < 4 * m + 6 := by omega
        have lt5 : 4 * m + 1 < 4 * m + 6 := by omega
        simpa [A047380.P303040601324258645.a, e1, e4, e5, lt1, lt4, lt5] using h
      have step7 : A047380.P303040601324258645.a (4 * m + 7) = A047380.P303040601324258645.a (4 * m + 6) + A047380.P303040601324258645.a (4 * m + 3) - A047380.P303040601324258645.a (4 * m + 2) := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4 * m + 7) (by show (5 : ℕ) ≤ 4 * m + 7; omega)
        have e1 : 4 * m + 7 - 1 = 4 * m + 6 := by omega
        have e4 : 4 * m + 7 - 4 = 4 * m + 3 := by omega
        have e5 : 4 * m + 7 - 5 = 4 * m + 2 := by omega
        have lt1 : 4 * m + 6 < 4 * m + 7 := by omega
        have lt4 : 4 * m + 3 < 4 * m + 7 := by omega
        have lt5 : 4 * m + 2 < 4 * m + 7 := by omega
        simpa [A047380.P303040601324258645.a, e1, e4, e5, lt1, lt4, lt5] using h
      have step8 : A047380.P303040601324258645.a (4 * m + 8) = A047380.P303040601324258645.a (4 * m + 7) + A047380.P303040601324258645.a (4 * m + 4) - A047380.P303040601324258645.a (4 * m + 3) := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 4, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4 * m + 8) (by show (5 : ℕ) ≤ 4 * m + 8; omega)
        have e1 : 4 * m + 8 - 1 = 4 * m + 7 := by omega
        have e4 : 4 * m + 8 - 4 = 4 * m + 4 := by omega
        have e5 : 4 * m + 8 - 5 = 4 * m + 3 := by omega
        have lt1 : 4 * m + 7 < 4 * m + 8 := by omega
        have lt4 : 4 * m + 4 < 4 * m + 8 := by omega
        have lt5 : 4 * m + 3 < 4 * m + 8 := by omega
        simpa [A047380.P303040601324258645.a, e1, e4, e5, lt1, lt4, lt5] using h
      have c5 : A047380.P303040601324258645.a (4 * m + 5) = 7 * (m : ℤ) + 9 := by
        rw [step5, ih4, ih1, ih0]
        ring
      have c6 : A047380.P303040601324258645.a (4 * m + 6) = 7 * (m : ℤ) + 11 := by
        rw [step6, c5, ih2, ih1]
        ring
      have c7 : A047380.P303040601324258645.a (4 * m + 7) = 7 * (m : ℤ) + 12 := by
        rw [step7, c6, ih3, ih2]
        ring
      have c8 : A047380.P303040601324258645.a (4 * m + 8) = 7 * (m : ℤ) + 15 := by
        rw [step8, c7, ih4, ih3]
        ring
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show 4 * (m + 1) = 4 * m + 4 by ring, ih4]
        push_cast
        ring
      · rw [show 4 * (m + 1) + 1 = 4 * m + 5 by ring, c5]
        push_cast
        ring
      · rw [show 4 * (m + 1) + 2 = 4 * m + 6 by ring, c6]
        push_cast
        ring
      · rw [show 4 * (m + 1) + 3 = 4 * m + 7 by ring, c7]
        push_cast
        ring
      · rw [show 4 * (m + 1) + 4 = 4 * m + 8 by ring, c8]
        push_cast
        ring
  have hseq : ∀ n : ℕ, P155914408480860189.a (n + 1) = P155914408480860189.a n + P155914408480860189.f1 (n + 1) := by
    intro n
    simp only [P155914408480860189.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hS_block : ∀ m : ℕ, P155914408480860189.a (4 * m) = 7 * m + 1 ∧ P155914408480860189.a (4 * m + 1) = 7 * m + 2 ∧ P155914408480860189.a (4 * m + 2) = 7 * m + 4 ∧ P155914408480860189.a (4 * m + 3) = 7 * m + 5 ∧ P155914408480860189.a (4 * m + 4) = 7 * m + 8 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [P155914408480860189.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
      · simp [P155914408480860189.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
      · simp [P155914408480860189.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
      · simp [P155914408480860189.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
      · simp [P155914408480860189.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
    | succ m IH =>
      obtain ⟨ih0, ih1, ih2, ih3, ih4⟩ := IH
      have hfv5 : P155914408480860189.f1 (4 * m + 5) = 1 := by
        have h := (hf_block (m + 1)).1
        rwa [show 4 * (m + 1) + 1 = 4 * m + 5 by ring] at h
      have hfv6 : P155914408480860189.f1 (4 * m + 6) = 2 := by
        have h := (hf_block (m + 1)).2.1
        rwa [show 4 * (m + 1) + 2 = 4 * m + 6 by ring] at h
      have hfv7 : P155914408480860189.f1 (4 * m + 7) = 1 := by
        have h := (hf_block (m + 1)).2.2.1
        rwa [show 4 * (m + 1) + 3 = 4 * m + 7 by ring] at h
      have hfv8 : P155914408480860189.f1 (4 * m + 8) = 3 := by
        have h := (hf_block (m + 1)).2.2.2
        rwa [show 4 * (m + 1) + 4 = 4 * m + 8 by ring] at h
      have c5 : P155914408480860189.a (4 * m + 5) = 7 * m + 9 := by
        have h := hseq (4 * m + 4)
        rw [show 4 * m + 4 + 1 = 4 * m + 5 by ring] at h
        rw [h, ih4, hfv5]
      have c6 : P155914408480860189.a (4 * m + 6) = 7 * m + 11 := by
        have h := hseq (4 * m + 5)
        rw [show 4 * m + 5 + 1 = 4 * m + 6 by ring] at h
        rw [h, c5, hfv6]
      have c7 : P155914408480860189.a (4 * m + 7) = 7 * m + 12 := by
        have h := hseq (4 * m + 6)
        rw [show 4 * m + 6 + 1 = 4 * m + 7 by ring] at h
        rw [h, c6, hfv7]
      have c8 : P155914408480860189.a (4 * m + 8) = 7 * m + 15 := by
        have h := hseq (4 * m + 7)
        rw [show 4 * m + 7 + 1 = 4 * m + 8 by ring] at h
        rw [h, c7, hfv8]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show 4 * (m + 1) = 4 * m + 4 by ring, ih4]
        ring
      · rw [show 4 * (m + 1) + 1 = 4 * m + 5 by ring, c5]
        ring
      · rw [show 4 * (m + 1) + 2 = 4 * m + 6 by ring, c6]
        ring
      · rw [show 4 * (m + 1) + 3 = 4 * m + 7 by ring, c7]
        ring
      · rw [show 4 * (m + 1) + 4 = 4 * m + 8 by ring, c8]
        ring
  intro n
  have hsub : n + 1 - 1 = n := by omega
  simp only [A047380, hsub]
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
    omega
  rcases hr with hr | hr | hr | hr
  · have hn : n = 4 * (n / 4) := by omega
    rw [hn, (hS_block (n / 4)).1, (hb_block (n / 4)).1]
    push_cast
    ring
  · have hn : n = 4 * (n / 4) + 1 := by omega
    rw [hn, (hS_block (n / 4)).2.1, (hb_block (n / 4)).2.1]
    push_cast
    ring
  · have hn : n = 4 * (n / 4) + 2 := by omega
    rw [hn, (hS_block (n / 4)).2.2.1, (hb_block (n / 4)).2.2.1]
    push_cast
    ring
  · have hn : n = 4 * (n / 4) + 3 := by omega
    rw [hn, (hS_block (n / 4)).2.2.2.1, (hb_block (n / 4)).2.2.2.1]
    push_cast
    ring
