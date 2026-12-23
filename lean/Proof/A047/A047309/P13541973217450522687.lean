import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-2)]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=1, a(4)=1, a(5)=2` -/
theorem A047309.P13541973217450522687.correct : A047309.P13541973217450522687.Spec := by
  have hb0 : A047309.P13541973217450522687.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 0) (by norm_num)
    simpa [A047309.P13541973217450522687.f1] using h
  have hb1 : A047309.P13541973217450522687.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 1) (by norm_num)
    simpa [A047309.P13541973217450522687.f1] using h
  have hb2 : A047309.P13541973217450522687.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 2) (by norm_num)
    simpa [A047309.P13541973217450522687.f1] using h
  have hb3 : A047309.P13541973217450522687.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 3) (by norm_num)
    simpa [A047309.P13541973217450522687.f1] using h
  have hb4 : A047309.P13541973217450522687.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 4) (by norm_num)
    simpa [A047309.P13541973217450522687.f1] using h
  have hb5 : A047309.P13541973217450522687.f1 5 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 5) (by norm_num)
    simpa [A047309.P13541973217450522687.f1] using h
  have hc0 : A047309.P17026201279636722837.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by norm_num)
    simpa [A047309.P17026201279636722837.a] using h
  have hc1 : A047309.P17026201279636722837.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by norm_num)
    simpa [A047309.P17026201279636722837.a] using h
  have hc2 : A047309.P17026201279636722837.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by norm_num)
    simpa [A047309.P17026201279636722837.a] using h
  have hc3 : A047309.P17026201279636722837.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by norm_num)
    simpa [A047309.P17026201279636722837.a] using h
  have hc4 : A047309.P17026201279636722837.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by norm_num)
    simpa [A047309.P17026201279636722837.a] using h
  have hc5 : A047309.P17026201279636722837.a 5 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by norm_num)
    simpa [A047309.P17026201279636722837.a] using h
  have hb_step : ∀ n, 6 ≤ n →
      A047309.P13541973217450522687.f1 n =
        A047309.P13541973217450522687.f1 (n - 5) ^
          A047309.P13541973217450522687.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 1, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := n) (by simpa using hn)
    have h1 : n - 5 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [A047309.P13541973217450522687.f1, h1, h2] using h
  have hc_step : ∀ n, 6 ≤ n →
      A047309.P17026201279636722837.a n =
        A047309.P17026201279636722837.a (n - 1) +
          A047309.P17026201279636722837.a (n - 5) -
            A047309.P17026201279636722837.a (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 5 < n := by omega
    have h3 : n - 6 < n := by omega
    simpa [A047309.P17026201279636722837.a, h1, h2, h3] using h
  have hb_pattern : ∀ n, 1 ≤ n →
      A047309.P13541973217450522687.f1 n =
        if n % 5 = 0 ∨ n % 5 = 1 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hlt : n < 6
      · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
          norm_num [hb1, hb2, hb3, hb4, hb5]
      · push Not at hlt
        rw [hb_step n hlt, ih (n - 5) (by omega) (by omega),
          ih (n - 2) (by omega) (by omega)]
        have hmod1 : (n - 5) % 5 = n % 5 := by omega
        have hmod2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
        rw [hmod1, hmod2]
        have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨
            n % 5 = 4 := by omega
        rcases hcases with hm | hm | hm | hm | hm <;> norm_num [hm]
  have hb_period : ∀ n, 6 ≤ n →
      A047309.P13541973217450522687.f1 n =
        A047309.P13541973217450522687.f1 (n - 5) := by
    intro n hn
    rw [hb_pattern n (by omega), hb_pattern (n - 5) (by omega)]
    have hm : (n - 5) % 5 = n % 5 := by omega
    rw [hm]
  have hmain : ∀ n,
      ((∑ j ∈ Finset.range (n + 1),
        A047309.P13541973217450522687.f1 j) : ℤ) =
        A047309.P17026201279636722837.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < 6
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, hb5,
            hc0, hc1, hc2, hc3, hc4, hc5]
      · push Not at hlt
        have hnat_n : ∑ j ∈ Finset.range (n + 1),
              A047309.P13541973217450522687.f1 j =
            ∑ j ∈ Finset.range ((n - 1) + 1),
              A047309.P13541973217450522687.f1 j +
              A047309.P13541973217450522687.f1 n := by
          have hr : n + 1 = ((n - 1) + 1) + 1 := by omega
          have hidx : (n - 1) + 1 = n := by omega
          rw [hr, Finset.sum_range_succ, hidx]
        have hnat_5 : ∑ j ∈ Finset.range ((n - 5) + 1),
              A047309.P13541973217450522687.f1 j =
            ∑ j ∈ Finset.range ((n - 6) + 1),
              A047309.P13541973217450522687.f1 j +
              A047309.P13541973217450522687.f1 (n - 5) := by
          have hr : (n - 5) + 1 = ((n - 6) + 1) + 1 := by omega
          have hidx : (n - 6) + 1 = n - 5 := by omega
          rw [hr, Finset.sum_range_succ, hidx]
        have hsum_n : ((∑ j ∈ Finset.range (n + 1),
              A047309.P13541973217450522687.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range ((n - 1) + 1),
              A047309.P13541973217450522687.f1 j) : ℤ) +
              (A047309.P13541973217450522687.f1 n : ℤ) := by
          exact_mod_cast hnat_n
        have hsum_5 : ((∑ j ∈ Finset.range ((n - 5) + 1),
              A047309.P13541973217450522687.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range ((n - 6) + 1),
              A047309.P13541973217450522687.f1 j) : ℤ) +
              (A047309.P13541973217450522687.f1 (n - 5) : ℤ) := by
          exact_mod_cast hnat_5
        have ih1 := ih (n - 1) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ih6 := ih (n - 6) (by omega)
        rw [ih5, ih6] at hsum_5
        have hdiff : (A047309.P13541973217450522687.f1 (n - 5) : ℤ) =
            A047309.P17026201279636722837.a (n - 5) -
              A047309.P17026201279636722837.a (n - 6) := by omega
        have hbn : (A047309.P13541973217450522687.f1 n : ℤ) =
            A047309.P17026201279636722837.a (n - 5) -
              A047309.P17026201279636722837.a (n - 6) := by
          rw [hb_period n hlt]
          exact hdiff
        rw [hsum_n, ih1, hbn, hc_step n hlt]
        ring
  intro n
  simp only [A047309.P13541973217450522687.a, A047309,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  exact hmain n
