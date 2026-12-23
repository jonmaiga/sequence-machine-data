import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=3` -/
theorem A047351.P8345673182573043312.correct : A047351.P8345673182573043312.Spec := by
  show ∀ n, (P8345673182573043312.a n : ℤ) = A047351 (n + 1)
  have hf0 : P8345673182573043312.f1 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by decide)
    simpa [P8345673182573043312.f1] using h0
  have hf1 : P8345673182573043312.f1 1 = 1 := by
    have h1 := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by decide)
    simpa [P8345673182573043312.f1] using h1
  have hf2 : P8345673182573043312.f1 2 = 1 := by
    have h2 := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by decide)
    simpa [P8345673182573043312.f1] using h2
  have hf3 : P8345673182573043312.f1 3 = 2 := by
    have h3 := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by decide)
    simpa [P8345673182573043312.f1] using h3
  have hf4 : P8345673182573043312.f1 4 = 3 := by
    have h4 := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by decide)
    simpa [P8345673182573043312.f1] using h4
  have hT0 : P4089173670636868111.a 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P4089173670636868111.a] using h0
  have hT1 : P4089173670636868111.a 1 = 1 := by
    have h1 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P4089173670636868111.a] using h1
  have hT2 : P4089173670636868111.a 2 = 2 := by
    have h2 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P4089173670636868111.a] using h2
  have hT3 : P4089173670636868111.a 3 = 4 := by
    have h3 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P4089173670636868111.a] using h3
  have hT4 : P4089173670636868111.a 4 = 7 := by
    have h4 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P4089173670636868111.a] using h4
  have hrec : ∀ m : ℕ, 5 ≤ m → P8345673182573043312.f1 m = P8345673182573043312.f1 (m - 4) ^ P8345673182573043312.f1 (m - 2) := by
    intro m hm
    have h1 := SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 1, 2, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := m) hm
    have hm4 : m - 4 < m := by omega
    have hm2 : m - 2 < m := by omega
    simpa [P8345673182573043312.f1, hm4, hm2] using h1
  have hblock : ∀ q : ℕ, P8345673182573043312.f1 (4 * q + 1) = 1 ∧ P8345673182573043312.f1 (4 * q + 2) = 1 ∧ P8345673182573043312.f1 (4 * q + 3) = 2 ∧ P8345673182573043312.f1 (4 * q + 4) = 3 := by
    intro q
    induction q with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hf1, hf2, hf3, hf4]
    | succ q ih =>
        obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
        have h5 : P8345673182573043312.f1 (4 * q + 5) = 1 := by
          have h := hrec (4 * q + 5) (by omega)
          have e1 : 4 * q + 5 - 4 = 4 * q + 1 := by omega
          have e2 : 4 * q + 5 - 2 = 4 * q + 3 := by omega
          rw [e1, e2, ih1, ih3] at h
          simpa using h
        have h6 : P8345673182573043312.f1 (4 * q + 6) = 1 := by
          have h := hrec (4 * q + 6) (by omega)
          have e1 : 4 * q + 6 - 4 = 4 * q + 2 := by omega
          have e2 : 4 * q + 6 - 2 = 4 * q + 4 := by omega
          rw [e1, e2, ih2, ih4] at h
          simpa using h
        have h7 : P8345673182573043312.f1 (4 * q + 7) = 2 := by
          have h := hrec (4 * q + 7) (by omega)
          have e1 : 4 * q + 7 - 4 = 4 * q + 3 := by omega
          have e2 : 4 * q + 7 - 2 = 4 * q + 5 := by omega
          rw [e1, e2, ih3, h5] at h
          simpa using h
        have h8 : P8345673182573043312.f1 (4 * q + 8) = 3 := by
          have h := hrec (4 * q + 8) (by omega)
          have e1 : 4 * q + 8 - 4 = 4 * q + 4 := by omega
          have e2 : 4 * q + 8 - 2 = 4 * q + 6 := by omega
          rw [e1, e2, ih4, h6] at h
          simpa using h
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [show 4 * (q + 1) + 1 = 4 * q + 5 by ring]
          exact h5
        · rw [show 4 * (q + 1) + 2 = 4 * q + 6 by ring]
          exact h6
        · rw [show 4 * (q + 1) + 3 = 4 * q + 7 by ring]
          exact h7
        · rw [show 4 * (q + 1) + 4 = 4 * q + 8 by ring]
          exact h8
  have hper : ∀ n : ℕ, 1 ≤ n → P8345673182573043312.f1 (n + 4) = P8345673182573043312.f1 n := by
    intro n hn
    obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r + 1 := ⟨(n - 1) / 4, (n - 1) % 4, by omega, by omega⟩
    interval_cases r
    · have hb1 := (hblock q).1
      have hb2 := (hblock (q + 1)).1
      have en : n = 4 * q + 1 := by omega
      rw [en, show 4 * q + 1 + 4 = 4 * (q + 1) + 1 by ring, hb2, hb1]
    · have hb1 := (hblock q).2.1
      have hb2 := (hblock (q + 1)).2.1
      have en : n = 4 * q + 2 := by omega
      rw [en, show 4 * q + 2 + 4 = 4 * (q + 1) + 2 by ring, hb2, hb1]
    · have hb1 := (hblock q).2.2.1
      have hb2 := (hblock (q + 1)).2.2.1
      have en : n = 4 * q + 3 := by omega
      rw [en, show 4 * q + 3 + 4 = 4 * (q + 1) + 3 by ring, hb2, hb1]
    · have hb1 := (hblock q).2.2.2
      have hb2 := (hblock (q + 1)).2.2.2
      have en : n = 4 * q + 4 := by omega
      rw [en, show 4 * q + 4 + 4 = 4 * (q + 1) + 4 by ring, hb2, hb1]
  have ha_eq : ∀ n : ℕ, P8345673182573043312.a n = ∑ j ∈ Finset.range (n + 1), P8345673182573043312.f1 j := by
    intro n
    simp [P8345673182573043312.a]
  have hdiffN : ∀ n : ℕ, 1 ≤ n → P8345673182573043312.a n = P8345673182573043312.a (n - 1) + P8345673182573043312.f1 n := by
    intro n hn
    rw [ha_eq n, ha_eq (n - 1)]
    have e : (n - 1) + 1 = n := by omega
    rw [e, Finset.sum_range_succ]
  have hdiffZ : ∀ n : ℕ, 1 ≤ n → (P8345673182573043312.a n : ℤ) = (P8345673182573043312.a (n - 1) : ℤ) + (P8345673182573043312.f1 n : ℤ) := by
    intro n hn
    exact_mod_cast hdiffN n hn
  have hS0 : P8345673182573043312.a 0 = 0 := by
    simp [P8345673182573043312.a, hf0]
  have hS1 : P8345673182573043312.a 1 = 1 := by
    have h := hdiffN 1 (by norm_num)
    simpa [hS0, hf1] using h
  have hS2 : P8345673182573043312.a 2 = 2 := by
    have h := hdiffN 2 (by norm_num)
    simpa [hS1, hf2] using h
  have hS3 : P8345673182573043312.a 3 = 4 := by
    have h := hdiffN 3 (by norm_num)
    simpa [hS2, hf3] using h
  have hS4 : P8345673182573043312.a 4 = 7 := by
    have h := hdiffN 4 (by norm_num)
    simpa [hS3, hf4] using h
  have hSrec : ∀ m : ℕ, 5 ≤ m → (P8345673182573043312.a m : ℤ) = (P8345673182573043312.a (m - 1) : ℤ) + (P8345673182573043312.a (m - 4) : ℤ) - (P8345673182573043312.a (m - 5) : ℤ) := by
    intro m hm
    have hd1 := hdiffZ m (by omega)
    have hd2 := hdiffZ (m - 4) (by omega)
    have e : m - 4 - 1 = m - 5 := by omega
    rw [e] at hd2
    have hperf : P8345673182573043312.f1 m = P8345673182573043312.f1 (m - 4) := by
      have h := hper (m - 4) (by omega)
      have e2 : m - 4 + 4 = m := by omega
      rw [e2] at h
      exact h
    rw [hd1, hperf, hd2]
    ring
  have hTrec : ∀ m : ℕ, 5 ≤ m → P4089173670636868111.a m = P4089173670636868111.a (m - 1) + P4089173670636868111.a (m - 4) - P4089173670636868111.a (m - 5) := by
    intro m hm
    have h1 := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) hm
    have hm1 : m - 1 < m := by omega
    have hm4 : m - 4 < m := by omega
    have hm5 : m - 5 < m := by omega
    simpa [P4089173670636868111.a, hm1, hm4, hm5] using h1
  have key_bound : ∀ N n : ℕ, n < N → (P8345673182573043312.a n : ℤ) = P4089173670636868111.a n := by
    intro N
    induction N with
    | zero =>
        intro n hn
        simp at hn
    | succ N ihN =>
        intro n hn
        by_cases hn5 : 5 ≤ n
        · rw [hSrec n hn5, hTrec n hn5, ihN (n - 1) (by omega), ihN (n - 4) (by omega), ihN (n - 5) (by omega)]
        · have hnlt : n < 5 := by omega
          interval_cases n
          · simp [hS0, hT0]
          · simp [hS1, hT1]
          · simp [hS2, hT2]
          · simp [hS3, hT3]
          · simp [hS4, hT4]
  intro n
  have h := key_bound (n + 1) n (by omega)
  simpa [A047351] using h
