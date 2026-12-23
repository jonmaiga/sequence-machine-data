import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3/(4-a(n-3))]` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047387.P10889957401027493341.correct : A047387.P10889957401027493341.Spec := by
  intro n
  have hf0 : P10889957401027493341.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 0) (by norm_num)
    simpa [P10889957401027493341.f1] using h
  have hf1 : P10889957401027493341.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 1) (by norm_num)
    simpa [P10889957401027493341.f1] using h
  have hf2 : P10889957401027493341.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 2) (by norm_num)
    simpa [P10889957401027493341.f1] using h
  have hf3 : P10889957401027493341.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 3) (by norm_num)
    simpa [P10889957401027493341.f1] using h
  have hb0 : A047387.P11567559832869142688.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hb1 : A047387.P11567559832869142688.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hb2 : A047387.P11567559832869142688.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hb3 : A047387.P11567559832869142688.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hf_step : ∀ n, 4 ≤ n →
      P10889957401027493341.f1 n = 3 / (4 - P10889957401027493341.f1 (n - 3)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 1, 3, 3] : List ℚ)
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [P10889957401027493341.f1, hlt] using h
  have hb_step : ∀ n, 4 ≤ n →
      A047387.P11567559832869142688.a n =
        A047387.P11567559832869142688.a (n - 1) +
          A047387.P11567559832869142688.a (n - 3) -
            A047387.P11567559832869142688.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047387.P11567559832869142688.a, h1, h3, h4] using h
  have hf_mod : ∀ n, P10889957401027493341.f1 n =
      if n = 0 then 1 else if n % 3 = 1 then 1 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3]
      · have hn : 4 ≤ n := by omega
        have hlt : n - 3 < n := by omega
        have ih' := ih (n - 3) hlt
        have hn0 : n ≠ 0 := by omega
        have hne : n - 3 ≠ 0 := by omega
        rw [hf_step n hn, ih']
        by_cases hm : n % 3 = 1
        · have hm3 : (n - 3) % 3 = 1 := by omega
          norm_num [hm, hm3, hn0, hne]
        · have hm3 : (n - 3) % 3 ≠ 1 := by omega
          norm_num [hm, hm3, hn0, hne]
  have hf_shift : ∀ n, 4 ≤ n →
      P10889957401027493341.f1 n = P10889957401027493341.f1 (n - 3) := by
    intro n hn
    have hmod : (n - 3) % 3 = n % 3 := by omega
    have hn0 : n ≠ 0 := by omega
    have hne : n - 3 ≠ 0 := by omega
    rw [hf_mod n, hf_mod (n - 3)]
    simp [hmod, hn0, hne]
  have hmain : ∀ n, ∑ j ∈ Finset.range (n + 1), P10889957401027493341.f1 j =
      (A047387.P11567559832869142688.a n : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;>
          norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
      · have hn : 4 ≤ n := by omega
        have e1 := ih (n - 1) (by omega)
        have e3 := ih (n - 3) (by omega)
        have e4 := ih (n - 4) (by omega)
        have hbQ : (A047387.P11567559832869142688.a n : ℚ) =
            (A047387.P11567559832869142688.a (n - 1) : ℚ) +
              (A047387.P11567559832869142688.a (n - 3) : ℚ) -
                (A047387.P11567559832869142688.a (n - 4) : ℚ) := by
          have hb := hb_step n hn
          exact_mod_cast hb
        have hfdiff : P10889957401027493341.f1 (n - 3) =
            (A047387.P11567559832869142688.a (n - 3) : ℚ) -
              (A047387.P11567559832869142688.a (n - 4) : ℚ) := by
          have hsum3 : ∑ j ∈ Finset.range (n - 3 + 1), P10889957401027493341.f1 j =
              ∑ j ∈ Finset.range (n - 4 + 1), P10889957401027493341.f1 j +
                P10889957401027493341.f1 (n - 4 + 1) := by
            rw [show n - 3 + 1 = (n - 4 + 1) + 1 by omega, Finset.sum_range_succ]
          rw [e3, e4, show n - 4 + 1 = n - 3 by omega] at hsum3
          linarith
        rw [show n - 1 + 1 = n by omega] at e1
        rw [show n + 1 = (n - 1 + 1) + 1 by omega, Finset.sum_range_succ,
          show n - 1 + 1 = n by omega, e1, hf_shift n hn]
        linarith [hbQ, hfdiff]
  simpa [P10889957401027493341.a, A047387] using hmain n
