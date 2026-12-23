import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(5, a(n-1))]` with `a(0)=0` -/
theorem A047225.P16235442488077075283.correct : A047225.P16235442488077075283.Spec := by
  intro n
  have hF0 : P16235442488077075283.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0] (fun n f1 => Nat.choose 5 (f1 (n - 1))) (n := 0) (by decide)
    simpa [P16235442488077075283.f1] using h
  have hFsucc : ∀ n, P16235442488077075283.f1 (n + 1) = Nat.choose 5 (P16235442488077075283.f1 n) := by
    intro n
    have h := SequenceMachineLib.rec_of_le [0] (fun n f1 => Nat.choose 5 (f1 (n - 1))) (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hn : n < n + 1 := by omega
    have hidx : n + 1 - 1 = n := by omega
    simpa [P16235442488077075283.f1, hn, hidx] using h
  have hF1 : P16235442488077075283.f1 1 = 1 := by
    simpa [hF0] using hFsucc 0
  have hF2 : P16235442488077075283.f1 2 = 5 := by
    simpa [hF1] using hFsucc 1
  have hB0 : P18263311134364995427.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (n := 0) (by decide)
    simpa [P18263311134364995427.a] using h
  have hB1 : P18263311134364995427.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (n := 1) (by decide)
    simpa [P18263311134364995427.a] using h
  have hB2 : ∀ n, P18263311134364995427.a (n + 2) = P18263311134364995427.a n + 6 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [0, 1] (fun n a => a (n - 2) + 6) (n := n + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    have hn : n < n + 2 := by omega
    have hidx : n + 2 - 2 = n := by omega
    simpa [P18263311134364995427.a, hn, hidx] using h
  have hAdef : ∀ n, P16235442488077075283.a n = ∑ j ∈ Finset.range (n + 1), P16235442488077075283.f1 j := by
    intro n
    simp [P16235442488077075283.a]
  have hAsucc : ∀ n, P16235442488077075283.a (n + 1) = P16235442488077075283.a n + P16235442488077075283.f1 (n + 1) := by
    intro n
    rw [hAdef (n + 1), hAdef n, Finset.sum_range_succ]
  have hA2 : ∀ n, P16235442488077075283.a (n + 2) = P16235442488077075283.a n + P16235442488077075283.f1 (n + 1) + P16235442488077075283.f1 (n + 2) := by
    intro n
    have e : n + 2 = n + 1 + 1 := by ring
    rw [e, hAsucc (n + 1), hAsucc n]
  have hA0 : P16235442488077075283.a 0 = 0 := by
    rw [hAdef 0]
    simp [hF0]
  have hA1 : P16235442488077075283.a 1 = 1 := by
    have h := hAsucc 0
    simpa [hA0, hF1] using h
  have key : ∀ n, P16235442488077075283.a n = P18263311134364995427.a n ∧ P16235442488077075283.a (n + 1) = P18263311134364995427.a (n + 1) ∧ ((P16235442488077075283.f1 (n + 1) = 1 ∧ P16235442488077075283.f1 (n + 2) = 5) ∨ (P16235442488077075283.f1 (n + 1) = 5 ∧ P16235442488077075283.f1 (n + 2) = 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩
      · rw [hA0, hB0]
      · simp [hA1, hB1]
      · simpa using hF1
      · simpa using hF2
    | succ n ih =>
      obtain ⟨hABn, hABn1, hAlt⟩ := ih
      have hFsum : P16235442488077075283.f1 (n + 1) + P16235442488077075283.f1 (n + 2) = 6 := by
        rcases hAlt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
      refine ⟨hABn1, ?_, ?_⟩
      · have e : n + 1 + 1 = n + 2 := by ring
        rw [e, hA2 n, hB2 n, hABn]
        omega
      · rcases hAlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Or.inr ⟨?_, ?_⟩
          · rw [show n + 1 + 1 = n + 2 by ring]
            exact h2
          · rw [show n + 1 + 2 = n + 2 + 1 by ring, hFsucc (n + 2), h2]
            simp
        · refine Or.inl ⟨?_, ?_⟩
          · rw [show n + 1 + 1 = n + 2 by ring]
            exact h2
          · rw [show n + 1 + 2 = n + 2 + 1 by ring, hFsucc (n + 2), h2]
            simp
  have hk := (key n).1
  rw [hk]
  simp [A047225]
