import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=2` -/
theorem A047231.P4085062104349925610.correct : A047231.P4085062104349925610.Spec := by
  show ∀ n, (P4085062104349925610.a n : ℤ) = A047231 (n + 1)
  have hf0 : P4085062104349925610.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P4085062104349925610.f1] using h
  have hf1 : P4085062104349925610.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P4085062104349925610.f1] using h
  have hf2 : P4085062104349925610.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P4085062104349925610.f1] using h
  have hf3 : P4085062104349925610.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P4085062104349925610.f1] using h
  have hstep : ∀ n, 4 ≤ n →
      P4085062104349925610.f1 n =
        SequenceMachineLib.digitalRoot (P4085062104349925610.f1 (n - 3) : ℤ) := by
    intro n hn
    have hlen : ([0, 3, 1, 2] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 3, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := n) hlen
    simpa [P4085062104349925610.f1, hlt] using h
  have hdr_le : ∀ z : ℤ, SequenceMachineLib.digitalRoot z ≤ 9 := by
    intro z
    unfold SequenceMachineLib.digitalRoot
    split_ifs with hz
    · omega
    · have hmod : (z.natAbs - 1) % 9 < 9 := Nat.mod_lt _ (by norm_num)
      omega
  have hfbound : ∀ n, P4085062104349925610.f1 n ≤ 9 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · rw [hstep n hn]
          exact hdr_le _
        · have hn4 : n < 4 := by omega
          interval_cases n
          · simp [hf0]
          · simp [hf1]
          · simp [hf2]
          · simp [hf3]
  have hdr_id : ∀ k : ℕ, k ≤ 9 → SequenceMachineLib.digitalRoot (k : ℤ) = k := by
    intro k hk
    interval_cases k <;> norm_num [SequenceMachineLib.digitalRoot]
  have hfperiod : ∀ n, 4 ≤ n →
      P4085062104349925610.f1 n = P4085062104349925610.f1 (n - 3) := by
    intro n hn
    rw [hstep n hn, hdr_id _ (hfbound (n - 3))]
  have ha : ∀ n, P4085062104349925610.a n =
      ∑ j ∈ Finset.range (n + 1), P4085062104349925610.f1 j := by
    intro n
    simp [P4085062104349925610.a]
  have hastep : ∀ n, 1 ≤ n → P4085062104349925610.a n =
      P4085062104349925610.a (n - 1) + P4085062104349925610.f1 n := by
    intro n hn
    have h1 : n - 1 + 1 = n := by omega
    rw [ha n, ha (n - 1), h1, Finset.sum_range_succ]
  have ha0 : P4085062104349925610.a 0 = 0 := by
    norm_num [ha, Finset.sum_range_succ, hf0]
  have ha1 : P4085062104349925610.a 1 = 3 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P4085062104349925610.a 2 = 4 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P4085062104349925610.a 3 = 6 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hB0 : P5841339266927411318.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P5841339266927411318.a] using h
  have hB1 : P5841339266927411318.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P5841339266927411318.a] using h
  have hB2 : P5841339266927411318.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P5841339266927411318.a] using h
  have hB3 : P5841339266927411318.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P5841339266927411318.a] using h
  have hBstep : ∀ n, 4 ≤ n → P5841339266927411318.a n =
      P5841339266927411318.a (n - 1) + P5841339266927411318.a (n - 3) -
        P5841339266927411318.a (n - 4) := by
    intro n hn
    have hlen : ([0, 3, 4, 6] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    simpa [P5841339266927411318.a, show n - 1 < n by omega, show n - 3 < n by omega,
      show n - 4 < n by omega] using h
  have hconv : ∀ n, A047231 (n + 1) = P5841339266927411318.a n := by
    intro n
    simp [A047231]
  have hmain : ∀ n, (P4085062104349925610.a n : ℤ) = P5841339266927411318.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · have ih1 := ih (n - 1) (by omega)
          have ih3 := ih (n - 3) (by omega)
          have ih4 := ih (n - 4) (by omega)
          have hAn := hastep n (by omega)
          have hA3 := hastep (n - 3) (by omega)
          have hsub : n - 3 - 1 = n - 4 := by omega
          rw [hsub] at hA3
          have hper := hfperiod n hn
          rw [hBstep n hn, ← ih1, ← ih3, ← ih4]
          have hAnz : (P4085062104349925610.a n : ℤ) =
              (P4085062104349925610.a (n - 1) : ℤ) +
                (P4085062104349925610.f1 n : ℤ) := by
            exact_mod_cast hAn
          have hA3z : (P4085062104349925610.a (n - 3) : ℤ) =
              (P4085062104349925610.a (n - 4) : ℤ) +
                (P4085062104349925610.f1 (n - 3) : ℤ) := by
            exact_mod_cast hA3
          have hperz : (P4085062104349925610.f1 n : ℤ) =
              (P4085062104349925610.f1 (n - 3) : ℤ) := by
            exact_mod_cast hper
          omega
        · have hn4 : n < 4 := by omega
          interval_cases n
          · rw [ha0, hB0]; norm_num
          · rw [ha1, hB1]; norm_num
          · rw [ha2, hB2]; norm_num
          · rw [ha3, hB3]; norm_num
  intro n
  rw [hconv n]
  exact hmain n
