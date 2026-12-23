import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(6, a(n-1))]` with `a(0)=0` -/
theorem A047274.P797336202772015951.correct : A047274.P797336202772015951.Spec := by
  intro n
  have hF0 : P797336202772015951.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0] (fun n f1 => Nat.choose 6 (f1 (n - 1))) (n := 0) (by decide)
    simpa [P797336202772015951.f1] using h
  have hFsucc : ∀ n, P797336202772015951.f1 (n + 1) = Nat.choose 6 (P797336202772015951.f1 n) := by
    intro n
    have h := SequenceMachineLib.rec_of_le [0] (fun n f1 => Nat.choose 6 (f1 (n - 1))) (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hn : n < n + 1 := by omega
    have hidx : n + 1 - 1 = n := by omega
    simpa [P797336202772015951.f1, hn, hidx] using h
  have hF1 : P797336202772015951.f1 1 = 1 := by
    have h := hFsucc 0
    rw [hF0] at h
    simpa using h
  have hF2 : P797336202772015951.f1 2 = 6 := by
    have h := hFsucc 1
    rw [hF1] at h
    have hc : Nat.choose 6 1 = 6 := by decide
    rw [hc] at h
    exact h
  have hR : ∀ n, (P797336202772015951.f1 (n + 1) = 1 ∧ P797336202772015951.f1 (n + 1 + 1) = 6) ∨ (P797336202772015951.f1 (n + 1) = 6 ∧ P797336202772015951.f1 (n + 1 + 1) = 1) := by
    intro n
    induction n with
    | zero =>
      left
      constructor
      · exact hF1
      · exact hF2
    | succ n ih =>
      cases ih with
      | inl h =>
        right
        have hnext : P797336202772015951.f1 (n + 1 + 1 + 1) = 1 := by
          have hh := hFsucc (n + 1 + 1)
          rw [h.2] at hh
          have hc : Nat.choose 6 6 = 1 := by decide
          rw [hc] at hh
          exact hh
        constructor
        · exact h.2
        · exact hnext
      | inr h =>
        left
        have hnext : P797336202772015951.f1 (n + 1 + 1 + 1) = 6 := by
          have hh := hFsucc (n + 1 + 1)
          rw [h.2] at hh
          have hc : Nat.choose 6 1 = 6 := by decide
          rw [hc] at hh
          exact hh
        constructor
        · exact h.2
        · exact hnext
  have hFsum : ∀ n, P797336202772015951.f1 (n + 1) + P797336202772015951.f1 (n + 1 + 1) = 7 := by
    intro n
    cases hR n with
    | inl h => rw [h.1, h.2]
    | inr h => rw [h.1, h.2]
  have hB0 : A047274.P7752692210425031981.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := 0) (by decide)
    simpa [A047274.P7752692210425031981.a] using h
  have hBsucc : ∀ n, A047274.P7752692210425031981.a (n + 1) = (7 * ((n + 1) + 1) : ℤ) - A047274.P7752692210425031981.a n - 13 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hn : n < n + 1 := by omega
    have hidx : n + 1 - 1 = n := by omega
    simpa [A047274.P7752692210425031981.a, hn, hidx] using h
  have hB2 : ∀ n, A047274.P7752692210425031981.a (n + 1 + 1) = A047274.P7752692210425031981.a n + 7 := by
    intro n
    have h1 := hBsucc n
    have h2 := hBsucc (n + 1)
    rw [h1] at h2
    push_cast at h2
    omega
  have hSstep : ∀ n, (∑ j ∈ Finset.range (n + 1 + 1), P797336202772015951.f1 j) = (∑ j ∈ Finset.range (n + 1), P797336202772015951.f1 j) + P797336202772015951.f1 (n + 1) := by
    intro n
    exact Finset.sum_range_succ _ _
  have hMain : ∀ n, ((∑ j ∈ Finset.range (n + 1), P797336202772015951.f1 j : ℕ) : ℤ) = A047274.P7752692210425031981.a n ∧ ((∑ j ∈ Finset.range (n + 1 + 1), P797336202772015951.f1 j : ℕ) : ℤ) = A047274.P7752692210425031981.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [Finset.sum_range_succ, hF0, hB0]
      · have hb1 : A047274.P7752692210425031981.a (0 + 1) = 1 := by
          have hb := hBsucc 0
          rw [hB0] at hb
          norm_num at hb
          exact hb
        rw [hb1]
        simp [Finset.sum_range_succ, hF0, hF1]
    | succ n ih =>
      obtain ⟨ih0, ih1⟩ := ih
      constructor
      · exact ih1
      · have hsumNat : (∑ j ∈ Finset.range (n + 1 + 1 + 1), P797336202772015951.f1 j) = (∑ j ∈ Finset.range (n + 1), P797336202772015951.f1 j) + 7 := by
          rw [hSstep (n + 1), hSstep n]
          have hs := hFsum n
          omega
        have hb2 := hB2 n
        rw [hsumNat]
        omega
  have hlast := (hMain n).1
  simpa [P797336202772015951.a, A047274] using hlast
