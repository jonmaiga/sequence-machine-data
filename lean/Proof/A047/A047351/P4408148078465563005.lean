import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=3` -/
theorem A047351.P4408148078465563005.correct : A047351.P4408148078465563005.Spec := by
  show ∀ n, (P4408148078465563005.a n : ℤ) = A047351 (n + 1)
  have hf0 : P4408148078465563005.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P4408148078465563005.f1] using h
  have hf1 : P4408148078465563005.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P4408148078465563005.f1] using h
  have hf2 : P4408148078465563005.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P4408148078465563005.f1] using h
  have hf3 : P4408148078465563005.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P4408148078465563005.f1] using h
  have hf4 : P4408148078465563005.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 2, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P4408148078465563005.f1] using h
  have hfstep : ∀ n, 5 ≤ n → P4408148078465563005.f1 n =
      SequenceMachineLib.digitalRoot (P4408148078465563005.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([0, 1, 1, 2, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 2, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P4408148078465563005.f1, hlt] using h
  have hf : ∀ n, P4408148078465563005.f1 n =
      if n = 0 then 0 else if n % 4 = 0 then 3 else if n % 4 = 3 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · rw [hfstep n hn, ih (n - 4) (by omega)]
          have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
            have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
            omega
          rcases hcases with hc | hc | hc | hc
          · have hm : (n - 4) % 4 = 0 := by omega
            have hn0 : n ≠ 0 := by omega
            have hn40 : n - 4 ≠ 0 := by omega
            norm_num [SequenceMachineLib.digitalRoot, hn0, hn40, hc, hm]
          · have hm : (n - 4) % 4 = 1 := by omega
            have hn0 : n ≠ 0 := by omega
            have hn40 : n - 4 ≠ 0 := by omega
            norm_num [SequenceMachineLib.digitalRoot, hn0, hn40, hc, hm]
          · have hm : (n - 4) % 4 = 2 := by omega
            have hn0 : n ≠ 0 := by omega
            have hn40 : n - 4 ≠ 0 := by omega
            norm_num [SequenceMachineLib.digitalRoot, hn0, hn40, hc, hm]
          · have hm : (n - 4) % 4 = 3 := by omega
            have hn0 : n ≠ 0 := by omega
            have hn40 : n - 4 ≠ 0 := by omega
            norm_num [SequenceMachineLib.digitalRoot, hn0, hn40, hc, hm]
        · have hn5 : n < 5 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
          · rw [hf4]; norm_num
  have hperiod : ∀ n, 1 ≤ n → P4408148078465563005.f1 (n + 4) = P4408148078465563005.f1 n := by
    intro n hn1
    have hstep := hfstep (n + 4) (by omega)
    have hsub : n + 4 - 4 = n := by omega
    rw [hsub] at hstep
    rw [hstep, hf n]
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    have hn0 : n ≠ 0 := by omega
    rcases hcases with hc | hc | hc | hc
    · norm_num [SequenceMachineLib.digitalRoot, hn0, hc]
    · norm_num [SequenceMachineLib.digitalRoot, hn0, hc]
    · norm_num [SequenceMachineLib.digitalRoot, hn0, hc]
    · norm_num [SequenceMachineLib.digitalRoot, hn0, hc]
  have hblock : ∀ m, P4408148078465563005.f1 (m + 1) + P4408148078465563005.f1 (m + 2) +
      P4408148078465563005.f1 (m + 3) + P4408148078465563005.f1 (m + 4) = 7 := by
    intro m
    induction m with
    | zero =>
        show P4408148078465563005.f1 1 + P4408148078465563005.f1 2 +
          P4408148078465563005.f1 3 + P4408148078465563005.f1 4 = 7
        simp [hf1, hf2, hf3, hf4]
    | succ m ih =>
        have hp : P4408148078465563005.f1 (m + 5) = P4408148078465563005.f1 (m + 1) :=
          hperiod (m + 1) (by omega)
        have ih' : P4408148078465563005.f1 (m + 1) + P4408148078465563005.f1 (m + 2) +
            P4408148078465563005.f1 (m + 3) + P4408148078465563005.f1 (m + 4) = 7 := ih
        show P4408148078465563005.f1 (m + 2) + P4408148078465563005.f1 (m + 3) +
          P4408148078465563005.f1 (m + 4) + P4408148078465563005.f1 (m + 5) = 7
        omega
  have hb0 : A047351.P4089173670636868111.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047351.P4089173670636868111.a] using h
  have hb1 : A047351.P4089173670636868111.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047351.P4089173670636868111.a] using h
  have hb2 : A047351.P4089173670636868111.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047351.P4089173670636868111.a] using h
  have hb3 : A047351.P4089173670636868111.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047351.P4089173670636868111.a] using h
  have hb4 : A047351.P4089173670636868111.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047351.P4089173670636868111.a] using h
  have hbstep : ∀ n, 5 ≤ n → A047351.P4089173670636868111.a n =
      A047351.P4089173670636868111.a (n - 1) + A047351.P4089173670636868111.a (n - 4) -
        A047351.P4089173670636868111.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 2, 4, 7] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    simpa [A047351.P4089173670636868111.a, h1, h4, h5] using h
  have hb5 : A047351.P4089173670636868111.a 5 = 8 := by
    have h := hbstep 5 (by norm_num)
    change A047351.P4089173670636868111.a 5 = A047351.P4089173670636868111.a 4 +
      A047351.P4089173670636868111.a 1 - A047351.P4089173670636868111.a 0 at h
    rw [hb4, hb1, hb0] at h
    omega
  have hb6 : A047351.P4089173670636868111.a 6 = 9 := by
    have h := hbstep 6 (by norm_num)
    change A047351.P4089173670636868111.a 6 = A047351.P4089173670636868111.a 5 +
      A047351.P4089173670636868111.a 2 - A047351.P4089173670636868111.a 1 at h
    rw [hb5, hb2, hb1] at h
    omega
  have hb7 : A047351.P4089173670636868111.a 7 = 11 := by
    have h := hbstep 7 (by norm_num)
    change A047351.P4089173670636868111.a 7 = A047351.P4089173670636868111.a 6 +
      A047351.P4089173670636868111.a 3 - A047351.P4089173670636868111.a 2 at h
    rw [hb6, hb3, hb2] at h
    omega
  have hb4step : ∀ m, A047351.P4089173670636868111.a (m + 4) =
      A047351.P4089173670636868111.a m + 7 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        by_cases hm : 4 ≤ m
        · have e4 : A047351.P4089173670636868111.a (m + 4) =
              A047351.P4089173670636868111.a (m + 3) + A047351.P4089173670636868111.a m -
                A047351.P4089173670636868111.a (m - 1) := by
            have h := hbstep (m + 4) (by omega)
            have s1 : m + 4 - 1 = m + 3 := by omega
            have s2 : m + 4 - 4 = m := by omega
            have s3 : m + 4 - 5 = m - 1 := by omega
            rw [s1, s2, s3] at h
            exact h
          have e3 : A047351.P4089173670636868111.a (m + 3) =
              A047351.P4089173670636868111.a (m + 2) + A047351.P4089173670636868111.a (m - 1) -
                A047351.P4089173670636868111.a (m - 2) := by
            have h := hbstep (m + 3) (by omega)
            have s1 : m + 3 - 1 = m + 2 := by omega
            have s2 : m + 3 - 4 = m - 1 := by omega
            have s3 : m + 3 - 5 = m - 2 := by omega
            rw [s1, s2, s3] at h
            exact h
          have e2 : A047351.P4089173670636868111.a (m + 2) =
              A047351.P4089173670636868111.a (m + 1) + A047351.P4089173670636868111.a (m - 2) -
                A047351.P4089173670636868111.a (m - 3) := by
            have h := hbstep (m + 2) (by omega)
            have s1 : m + 2 - 1 = m + 1 := by omega
            have s2 : m + 2 - 4 = m - 2 := by omega
            have s3 : m + 2 - 5 = m - 3 := by omega
            rw [s1, s2, s3] at h
            exact h
          have e1 : A047351.P4089173670636868111.a (m + 1) =
              A047351.P4089173670636868111.a m + A047351.P4089173670636868111.a (m - 3) -
                A047351.P4089173670636868111.a (m - 4) := by
            have h := hbstep (m + 1) (by omega)
            have s1 : m + 1 - 1 = m := by omega
            have s2 : m + 1 - 4 = m - 3 := by omega
            have s3 : m + 1 - 5 = m - 4 := by omega
            rw [s1, s2, s3] at h
            exact h
          have ih4 := ih (m - 4) (by omega)
          have sm : m - 4 + 4 = m := by omega
          rw [sm] at ih4
          omega
        · have hm4 : m < 4 := by omega
          interval_cases m
          · show A047351.P4089173670636868111.a 4 = A047351.P4089173670636868111.a 0 + 7
            simp [hb0, hb4]
          · show A047351.P4089173670636868111.a 5 = A047351.P4089173670636868111.a 1 + 7
            simp [hb1, hb5]
          · show A047351.P4089173670636868111.a 6 = A047351.P4089173670636868111.a 2 + 7
            simp [hb2, hb6]
          · show A047351.P4089173670636868111.a 7 = A047351.P4089173670636868111.a 3 + 7
            simp [hb3, hb7]
  have ha : ∀ n, P4408148078465563005.a n =
      ∑ j ∈ Finset.range (n + 1), P4408148078465563005.f1 j := by
    intro n
    simp [P4408148078465563005.a]
  have hsumstep : ∀ m, P4408148078465563005.a (m + 4) = P4408148078465563005.a m + 7 := by
    intro m
    have hb := hblock m
    simp only [ha, Finset.sum_range_succ]
    omega
  have hAeq : ∀ n, A047351 (n + 1) = A047351.P4089173670636868111.a n := by
    intro n
    simp [A047351]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : 4 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih_m := ih m (by omega)
        rw [hAeq m] at ih_m
        rw [hAeq (m + 4)]
        have hcast : (P4408148078465563005.a (m + 4) : ℤ) =
            (P4408148078465563005.a m : ℤ) + 7 := by
          have h := hsumstep m
          omega
        rw [hcast, ih_m, hb4step m]
      · have hn4 : n < 4 := by omega
        interval_cases n
        · rw [hAeq 0]; simp [ha, hb0, hf0, Finset.sum_range_succ]
        · rw [hAeq 1]; simp [ha, hb1, hf0, hf1, Finset.sum_range_succ]
        · rw [hAeq 2]; simp [ha, hb2, hf0, hf1, hf2, Finset.sum_range_succ]
        · rw [hAeq 3]; simp [ha, hb3, hf0, hf1, hf2, hf3, Finset.sum_range_succ]
