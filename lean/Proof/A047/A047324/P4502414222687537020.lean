import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=1, a(4)=1` -/
theorem A047324.P4502414222687537020.correct : A047324.P4502414222687537020.Spec := by
  show ∀ n, (P4502414222687537020.a n : ℤ) = A047324 (n + 1)
  have hf0 : P4502414222687537020.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3, 1, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P4502414222687537020.f1] using h
  have hf1 : P4502414222687537020.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3, 1, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P4502414222687537020.f1] using h
  have hf2 : P4502414222687537020.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3, 1, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P4502414222687537020.f1] using h
  have hf3 : P4502414222687537020.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3, 1, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P4502414222687537020.f1] using h
  have hf4 : P4502414222687537020.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3, 1, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P4502414222687537020.f1] using h
  have hstep : ∀ n, 5 ≤ n →
      P4502414222687537020.f1 n =
        SequenceMachineLib.digitalRoot (P4502414222687537020.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([0, 2, 3, 1, 1] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 2, 3, 1, 1]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P4502414222687537020.f1, hlt] using h
  have hf : ∀ n, P4502414222687537020.f1 n =
      if n = 0 then 0 else if n % 4 = 2 then 3 else if n % 4 = 1 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · rw [hstep n hn, ih (n - 4) (by omega)]
          have hn0 : n ≠ 0 := by omega
          have hnm0 : n - 4 ≠ 0 := by omega
          by_cases hm2 : n % 4 = 2
          · have hm2' : (n - 4) % 4 = 2 := by omega
            norm_num [SequenceMachineLib.digitalRoot, hn0, hnm0, hm2, hm2']
          · by_cases hm1 : n % 4 = 1
            · have hm2' : (n - 4) % 4 ≠ 2 := by omega
              have hm1' : (n - 4) % 4 = 1 := by omega
              norm_num [SequenceMachineLib.digitalRoot, hn0, hnm0, hm2, hm2', hm1, hm1']
            · have hm2' : (n - 4) % 4 ≠ 2 := by omega
              have hm1' : (n - 4) % 4 ≠ 1 := by omega
              norm_num [SequenceMachineLib.digitalRoot, hn0, hnm0, hm2, hm2', hm1, hm1']
        · have hn5 : n < 5 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
          · rw [hf4]; norm_num
  have hblock : ∀ m, P4502414222687537020.f1 (m + 1) + P4502414222687537020.f1 (m + 2) +
      P4502414222687537020.f1 (m + 3) + P4502414222687537020.f1 (m + 4) = 7 := by
    intro m
    have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    have hz1 : m + 1 ≠ 0 := by omega
    have hz2 : m + 2 ≠ 0 := by omega
    have hz3 : m + 3 ≠ 0 := by omega
    have hz4 : m + 4 ≠ 0 := by omega
    rw [hf (m + 1), hf (m + 2), hf (m + 3), hf (m + 4)]
    rcases hm with hm | hm | hm | hm
    · have h1 : (m + 1) % 4 = 1 := by omega
      have h2 : (m + 2) % 4 = 2 := by omega
      have h3 : (m + 3) % 4 = 3 := by omega
      have h4 : (m + 4) % 4 = 0 := by omega
      norm_num [hz1, hz2, hz3, hz4, h1, h2, h3, h4]
    · have h1 : (m + 1) % 4 = 2 := by omega
      have h2 : (m + 2) % 4 = 3 := by omega
      have h3 : (m + 3) % 4 = 0 := by omega
      have h4 : (m + 4) % 4 = 1 := by omega
      norm_num [hz1, hz2, hz3, hz4, h1, h2, h3, h4]
    · have h1 : (m + 1) % 4 = 3 := by omega
      have h2 : (m + 2) % 4 = 0 := by omega
      have h3 : (m + 3) % 4 = 1 := by omega
      have h4 : (m + 4) % 4 = 2 := by omega
      norm_num [hz1, hz2, hz3, hz4, h1, h2, h3, h4]
    · have h1 : (m + 1) % 4 = 0 := by omega
      have h2 : (m + 2) % 4 = 1 := by omega
      have h3 : (m + 3) % 4 = 2 := by omega
      have h4 : (m + 4) % 4 = 3 := by omega
      norm_num [hz1, hz2, hz3, hz4, h1, h2, h3, h4]
  have ha : ∀ n, P4502414222687537020.a n =
      ∑ j ∈ Finset.range (n + 1), P4502414222687537020.f1 j := by
    intro n
    simp [P4502414222687537020.a]
  have hsumstep : ∀ m, P4502414222687537020.a (m + 4) = P4502414222687537020.a m + 7 := by
    intro m
    have hb := hblock m
    simp only [ha, Finset.sum_range_succ]
    omega
  have hb0 : A047324.P9945342899433440755.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hb1 : A047324.P9945342899433440755.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hb2 : A047324.P9945342899433440755.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hb3 : A047324.P9945342899433440755.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hb4 : A047324.P9945342899433440755.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hbstep : ∀ n, 5 ≤ n →
      A047324.P9945342899433440755.a n =
        A047324.P9945342899433440755.a (n - 1) + A047324.P9945342899433440755.a (n - 4) -
          A047324.P9945342899433440755.a (n - 5) := by
    intro n hn
    have hlen : ([(0 : ℤ), 2, 5, 6, 7] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 5, 6, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    simpa [A047324.P9945342899433440755.a, h1, h4, h5] using h
  have hbblock : ∀ m, A047324.P9945342899433440755.a (m + 4) =
      A047324.P9945342899433440755.a m + 7 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        by_cases hm : m = 0
        · subst hm
          norm_num [hb0, hb4]
        · have ih' := ih (m - 1) (by omega)
          have e0 : m - 1 + 4 = m + 3 := by omega
          rw [e0] at ih'
          have hs := hbstep (m + 4) (by omega)
          have e1 : m + 4 - 1 = m + 3 := by omega
          have e2 : m + 4 - 4 = m := by omega
          have e3 : m + 4 - 5 = m - 1 := by omega
          rw [e1, e2, e3] at hs
          rw [hs]
          omega
  have hall : ∀ n, (P4502414222687537020.a n : ℤ) =
      A047324.P9945342899433440755.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
          have ih_m := ih m (by omega)
          rw [hbblock m]
          have hcast : (P4502414222687537020.a (m + 4) : ℤ) =
              (P4502414222687537020.a m : ℤ) + 7 := by
            have h := hsumstep m
            omega
          rw [hcast, ih_m]
        · have hn4 : n < 4 := by omega
          interval_cases n
          · norm_num [ha, hb0, Finset.sum_range_succ, hf0]
          · norm_num [ha, hb1, Finset.sum_range_succ, hf0, hf1]
          · norm_num [ha, hb2, Finset.sum_range_succ, hf0, hf1, hf2]
          · norm_num [ha, hb3, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  intro n
  have e : A047324 (n + 1) = A047324.P9945342899433440755.a n := by
    simp [A047324]
  rw [e]
  exact hall n
