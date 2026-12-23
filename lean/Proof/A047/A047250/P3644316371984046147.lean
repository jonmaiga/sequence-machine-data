import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=1, a(4)=1` -/
theorem A047250.P3644316371984046147.correct : A047250.P3644316371984046147.Spec := by
  have hf0 : P3644316371984046147.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P3644316371984046147.f1] using h
  have hf1 : P3644316371984046147.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P3644316371984046147.f1] using h
  have hf2 : P3644316371984046147.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P3644316371984046147.f1] using h
  have hf3 : P3644316371984046147.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P3644316371984046147.f1] using h
  have hf4 : P3644316371984046147.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 1, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P3644316371984046147.f1] using h
  have hFrec : ∀ k, 5 ≤ k → P3644316371984046147.f1 k = SequenceMachineLib.digitalRoot (P3644316371984046147.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 3, 1, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P3644316371984046147.f1, hlt] using h
  have hFform : ∀ k, P3644316371984046147.f1 k = if k = 0 then 0 else if k % 4 = 1 then 3 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        rw [hFrec k hk5, ih']
        by_cases h1 : (k - 4) % 4 = 1
        · have hk1 : k % 4 = 1 := by omega
          have hk0 : k ≠ 0 := by omega
          have hk40 : k - 4 ≠ 0 := by omega
          simp [h1, hk1, hk0, hk40]
          norm_num [SequenceMachineLib.digitalRoot]
        · have hk1 : k % 4 ≠ 1 := by omega
          have hk0 : k ≠ 0 := by omega
          have hk40 : k - 4 ≠ 0 := by omega
          simp [h1, hk1, hk0, hk40]
          norm_num [SequenceMachineLib.digitalRoot]
  have hb0 : A047250.P17730186097441094621.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 4, 5] (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [A047250.P17730186097441094621.a] using h
  have hb1 : A047250.P17730186097441094621.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 4, 5] (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [A047250.P17730186097441094621.a] using h
  have hb2 : A047250.P17730186097441094621.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 4, 5] (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [A047250.P17730186097441094621.a] using h
  have hb3 : A047250.P17730186097441094621.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 4, 5] (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [A047250.P17730186097441094621.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047250.P17730186097441094621.a k = A047250.P17730186097441094621.a (k - 4) + 6 := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 3, 4, 5] (fun n a => a (n - 4) + 6) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [A047250.P17730186097441094621.a, hlt] using h
  have hA_apply : ∀ n, P3644316371984046147.a n = ∑ j ∈ Finset.range (n + 1), P3644316371984046147.f1 j := by
    intro n
    simp [P3644316371984046147.a]
  have hAstep : ∀ m, 1 ≤ m → P3644316371984046147.a m = P3644316371984046147.a (m - 1) + P3644316371984046147.f1 m := by
    intro m hm
    rw [hA_apply m, hA_apply (m - 1)]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, Finset.sum_range_succ]
  have ha0 : P3644316371984046147.a 0 = 0 := by
    simp [hA_apply, hf0]
  have ha1 : P3644316371984046147.a 1 = 3 := by
    have h := hAstep 1 (by omega)
    simpa [ha0, hf1] using h
  have ha2 : P3644316371984046147.a 2 = 4 := by
    have h := hAstep 2 (by omega)
    simpa [ha1, hf2] using h
  have ha3 : P3644316371984046147.a 3 = 5 := by
    have h := hAstep 3 (by omega)
    simpa [ha2, hf3] using h
  have hsum6 : ∀ n, 4 ≤ n → P3644316371984046147.f1 (n - 3) + P3644316371984046147.f1 (n - 2) + P3644316371984046147.f1 (n - 1) + P3644316371984046147.f1 n = 6 := by
    intro n hn
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rw [hFform (n - 3), hFform (n - 2), hFform (n - 1), hFform n]
    rcases hcases with hm | hm | hm | hm
    · have e3 : (n - 3) % 4 = 1 := by omega
      have e2 : (n - 2) % 4 = 2 := by omega
      have e1 : (n - 1) % 4 = 3 := by omega
      have e0 : n % 4 = 0 := by omega
      simp [show n - 3 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n ≠ 0 by omega, e3, e2, e1, e0]
    · have e3 : (n - 3) % 4 = 2 := by omega
      have e2 : (n - 2) % 4 = 3 := by omega
      have e1 : (n - 1) % 4 = 0 := by omega
      have e0 : n % 4 = 1 := by omega
      simp [show n - 3 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n ≠ 0 by omega, e3, e2, e1, e0]
    · have e3 : (n - 3) % 4 = 3 := by omega
      have e2 : (n - 2) % 4 = 0 := by omega
      have e1 : (n - 1) % 4 = 1 := by omega
      have e0 : n % 4 = 2 := by omega
      simp [show n - 3 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n ≠ 0 by omega, e3, e2, e1, e0]
    · have e3 : (n - 3) % 4 = 0 := by omega
      have e2 : (n - 2) % 4 = 1 := by omega
      have e1 : (n - 1) % 4 = 2 := by omega
      have e0 : n % 4 = 3 := by omega
      simp [show n - 3 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n ≠ 0 by omega, e3, e2, e1, e0]
  have hA4 : ∀ n, 4 ≤ n → P3644316371984046147.a n = P3644316371984046147.a (n - 4) + 6 := by
    intro n hn
    have s1 := hAstep n (by omega)
    have s2 := hAstep (n - 1) (by omega)
    have s3 := hAstep (n - 2) (by omega)
    have s4 := hAstep (n - 3) (by omega)
    have e2 : n - 1 - 1 = n - 2 := by omega
    have e3 : n - 2 - 1 = n - 3 := by omega
    have e4 : n - 3 - 1 = n - 4 := by omega
    rw [e2] at s2
    rw [e3] at s3
    rw [e4] at s4
    rw [s1, s2, s3, s4]
    have hs := hsum6 n hn
    omega
  have key : ∀ n, P3644316371984046147.a n = A047250.P17730186097441094621.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        rw [hA4 n hn4, hBrec n hn4, ih (n - 4) (by omega)]
  intro n
  simp only [A047250, Nat.add_sub_cancel, key n]
