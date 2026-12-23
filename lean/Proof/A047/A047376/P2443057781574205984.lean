import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047376.P2443057781574205984.correct : A047376.P2443057781574205984.Spec := by
  show ∀ n, (A047376.P2443057781574205984.a n : ℤ) = A047376 (n + 1)
  have hf0 : P2443057781574205984.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P2443057781574205984.f1] using h
  have hf1 : P2443057781574205984.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P2443057781574205984.f1] using h
  have hf2 : P2443057781574205984.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P2443057781574205984.f1] using h
  have hf3 : P2443057781574205984.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P2443057781574205984.f1] using h
  have hstep : ∀ n, 4 ≤ n →
      P2443057781574205984.f1 n =
        SequenceMachineLib.digitalRoot (P2443057781574205984.f1 (n - 3) : ℤ) := by
    intro n hn
    have hlen : ([1, 3, 1, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 1, 3] : List ℕ)
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := n) hlen
    simpa [P2443057781574205984.f1, hlt] using h
  have hval : ∀ n, P2443057781574205984.f1 n = 1 ∨ P2443057781574205984.f1 n = 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · rw [hstep n hn]
          rcases ih (n - 3) (by omega) with hh | hh
          · left
            rw [hh]
            norm_num [SequenceMachineLib.digitalRoot]
          · right
            rw [hh]
            norm_num [SequenceMachineLib.digitalRoot]
        · have hn4 : n < 4 := by omega
          interval_cases n
          · left
            exact hf0
          · right
            exact hf1
          · left
            exact hf2
          · right
            exact hf3
  have hper : ∀ n, 4 ≤ n → P2443057781574205984.f1 n = P2443057781574205984.f1 (n - 3) := by
    intro n hn
    rw [hstep n hn]
    rcases hval (n - 3) with hh | hh
    · rw [hh]
      norm_num [SequenceMachineLib.digitalRoot]
    · rw [hh]
      norm_num [SequenceMachineLib.digitalRoot]
  have ha : ∀ n, P2443057781574205984.a n =
      ∑ j ∈ Finset.range (n + 1), P2443057781574205984.f1 j := by
    intro n
    simp [P2443057781574205984.a]
  have hastep : ∀ m, P2443057781574205984.a (m + 1) =
      P2443057781574205984.a m + P2443057781574205984.f1 (m + 1) := by
    intro m
    have h1 := ha (m + 1)
    rw [Finset.sum_range_succ, ← ha m] at h1
    exact h1
  have hB0 : A047376.P16363263419380333710.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047376.P16363263419380333710.a] using h
  have hB1 : A047376.P16363263419380333710.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047376.P16363263419380333710.a] using h
  have hB2 : A047376.P16363263419380333710.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047376.P16363263419380333710.a] using h
  have hB3 : A047376.P16363263419380333710.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047376.P16363263419380333710.a] using h
  have hBstep : ∀ n, 4 ≤ n →
      A047376.P16363263419380333710.a n =
        A047376.P16363263419380333710.a (n - 1) +
          A047376.P16363263419380333710.a (n - 3) -
          A047376.P16363263419380333710.a (n - 4) := by
    intro n hn
    have hlen : ([1, 4, 5, 8] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    simpa [A047376.P16363263419380333710.a, h1, h2, h3] using h
  have hBstep4 : ∀ m, A047376.P16363263419380333710.a (m + 4) =
      A047376.P16363263419380333710.a (m + 3) +
        A047376.P16363263419380333710.a (m + 1) -
        A047376.P16363263419380333710.a m := by
    intro m
    have hh := hBstep (m + 4) (by omega)
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 3 = m + 1 := by omega
    have e3 : m + 4 - 4 = m := by omega
    rw [e1, e2, e3] at hh
    exact hh
  have hRHS : ∀ k, A047376 (k + 1) = A047376.P16363263419380333710.a k := by
    intro k
    simp [A047376]
  have hmain : ∀ n, (P2443057781574205984.a n : ℤ) =
      A047376.P16363263419380333710.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
          have ihm := ih m (by omega)
          have ihm1 := ih (m + 1) (by omega)
          have ihm3 := ih (m + 3) (by omega)
          have hfstep : P2443057781574205984.f1 (m + 4) =
              P2443057781574205984.f1 (m + 1) := by
            have hh := hper (m + 4) (by omega)
            have ee : m + 4 - 3 = m + 1 := by omega
            rw [ee] at hh
            exact hh
          have h4nat : P2443057781574205984.a (m + 4) =
              P2443057781574205984.a (m + 3) + P2443057781574205984.f1 (m + 4) :=
            hastep (m + 3)
          have h1nat : P2443057781574205984.a (m + 1) =
              P2443057781574205984.a m + P2443057781574205984.f1 (m + 1) :=
            hastep m
          rw [hBstep4 m]
          omega
        · have hn4 : n < 4 := by omega
          interval_cases n
          · norm_num [ha, Finset.sum_range_succ, hf0, hB0]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hB1]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hB2]
          · norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hB3]
  intro n
  rw [hRHS n]
  exact hmain n
