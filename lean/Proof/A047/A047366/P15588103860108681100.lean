import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=1, a(4)=3` -/
theorem A047366.P15588103860108681100.correct : A047366.P15588103860108681100.Spec := by
  show ∀ n, (P15588103860108681100.a n : ℤ) = A047366 (n + 1)
  have hf0 : P15588103860108681100.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P15588103860108681100.f1] using h
  have hf1 : P15588103860108681100.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P15588103860108681100.f1] using h
  have hf2 : P15588103860108681100.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P15588103860108681100.f1] using h
  have hf3 : P15588103860108681100.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P15588103860108681100.f1] using h
  have hf4 : P15588103860108681100.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 1, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P15588103860108681100.f1] using h
  have hstepF : ∀ n, 5 ≤ n →
      P15588103860108681100.f1 n =
        SequenceMachineLib.digitalRoot (P15588103860108681100.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([1, 2, 1, 1, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 2, 1, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P15588103860108681100.f1, hlt] using h
  have hf : ∀ n, P15588103860108681100.f1 n =
      (if n = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 0 then 3 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · have hne : n - 4 ≠ 0 := by omega
          have hn0 : n ≠ 0 := by omega
          have hm : (n - 4) % 4 = n % 4 := by omega
          rw [hstepF n hn, ih (n - 4) (by omega), if_neg hne, hm, if_neg hn0]
          by_cases hm1 : n % 4 = 1
          · rw [if_pos hm1]
            norm_num [SequenceMachineLib.digitalRoot]
          · by_cases hm0 : n % 4 = 0
            · rw [if_neg hm1, if_pos hm0]
              norm_num [SequenceMachineLib.digitalRoot]
            · rw [if_neg hm1, if_neg hm0]
              norm_num [SequenceMachineLib.digitalRoot]
        · have hn5 : n < 5 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
          · rw [hf4]; norm_num
  have hdr : ∀ n, SequenceMachineLib.digitalRoot (P15588103860108681100.f1 n : ℤ) =
      P15588103860108681100.f1 n := by
    intro n
    rw [hf n]
    by_cases hn0 : n = 0
    · rw [if_pos hn0]
      norm_num [SequenceMachineLib.digitalRoot]
    · rw [if_neg hn0]
      by_cases hm1 : n % 4 = 1
      · rw [if_pos hm1]
        norm_num [SequenceMachineLib.digitalRoot]
      · by_cases hm0 : n % 4 = 0
        · rw [if_neg hm1, if_pos hm0]
          norm_num [SequenceMachineLib.digitalRoot]
        · rw [if_neg hm1, if_neg hm0]
          norm_num [SequenceMachineLib.digitalRoot]
  have ha : ∀ n, P15588103860108681100.a n =
      ∑ j ∈ Finset.range (n + 1), P15588103860108681100.f1 j := by
    intro n
    simp [P15588103860108681100.a]
  have hadiff : ∀ m, P15588103860108681100.a (m + 1) =
      P15588103860108681100.a m + P15588103860108681100.f1 (m + 1) := by
    intro m
    rw [ha (m + 1), ha m]
    exact Finset.sum_range_succ _ _
  have hb0 : A047366.P18253139428526097178.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047366.P18253139428526097178.a] using h
  have hb1 : A047366.P18253139428526097178.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047366.P18253139428526097178.a] using h
  have hb2 : A047366.P18253139428526097178.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047366.P18253139428526097178.a] using h
  have hb3 : A047366.P18253139428526097178.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047366.P18253139428526097178.a] using h
  have hb4 : A047366.P18253139428526097178.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047366.P18253139428526097178.a] using h
  have hstepB : ∀ n, 5 ≤ n →
      A047366.P18253139428526097178.a n =
        A047366.P18253139428526097178.a (n - 1) + A047366.P18253139428526097178.a (n - 4) -
          A047366.P18253139428526097178.a (n - 5) := by
    intro n hn
    have hlen : ([1, 3, 4, 5, 8] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    simpa [A047366.P18253139428526097178.a, h1, h4, h5] using h
  have hmain : ∀ n, (P15588103860108681100.a n : ℤ) =
      A047366.P18253139428526097178.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
          have ih4 := ih (m + 4) (by omega)
          have ih1 := ih (m + 1) (by omega)
          have ih0 := ih m (by omega)
          have hB : A047366.P18253139428526097178.a (m + 5) =
              A047366.P18253139428526097178.a (m + 4) +
                A047366.P18253139428526097178.a (m + 1) -
                A047366.P18253139428526097178.a m := hstepB (m + 5) (by omega)
          have ha5 : P15588103860108681100.a (m + 5) =
              P15588103860108681100.a (m + 4) + P15588103860108681100.f1 (m + 5) :=
            hadiff (m + 4)
          have ha1 : P15588103860108681100.a (m + 1) =
              P15588103860108681100.a m + P15588103860108681100.f1 (m + 1) := hadiff m
          have hf5 : P15588103860108681100.f1 (m + 5) = P15588103860108681100.f1 (m + 1) := by
            calc P15588103860108681100.f1 (m + 5) =
                SequenceMachineLib.digitalRoot (P15588103860108681100.f1 (m + 1) : ℤ) :=
                  hstepF (m + 5) (by omega)
              _ = P15588103860108681100.f1 (m + 1) := hdr (m + 1)
          rw [hB, ← ih4, ← ih1, ← ih0]
          omega
        · have hn5 : n < 5 := by omega
          interval_cases n
          · norm_num [ha, Finset.sum_range_succ, hf0, hb0]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hb1]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hb2]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb3]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb4]
  intro n
  simpa [A047366] using hmain n
