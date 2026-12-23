import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A016873(n)%A047552(n+1)` -/
theorem A047384.P916660674046677791.correct : A047384.P916660674046677791.Spec := by
  have hArec : ∀ n : ℕ, 4 ≤ n →
        A047384.P10593190463419592005.a n =
          A047384.P10593190463419592005.a (n - 1) +
            A047384.P10593190463419592005.a (n - 3) -
            A047384.P10593190463419592005.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show List.length ([0, 1, 5, 7] : List ℤ) ≤ n by simpa using hn)
    simp only [A047384.P10593190463419592005.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hBrec : ∀ n : ℕ, 4 ≤ n →
      A047552.P10115877603424212066.a n =
        A047552.P10115877603424212066.a (n - 1) +
          A047552.P10115877603424212066.a (n - 3) -
          A047552.P10115877603424212066.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 6, 7, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show List.length ([2, 6, 7, 10] : List ℤ) ≤ n by simpa using hn)
    simp only [A047552.P10115877603424212066.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hA0 : A047384.P10593190463419592005.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 0 < List.length ([0, 1, 5, 7] : List ℤ) by decide)
    simpa [A047384.P10593190463419592005.a] using h
  have hA1 : A047384.P10593190463419592005.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 1 < List.length ([0, 1, 5, 7] : List ℤ) by decide)
    simpa [A047384.P10593190463419592005.a] using h
  have hA2 : A047384.P10593190463419592005.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 2 < List.length ([0, 1, 5, 7] : List ℤ) by decide)
    simpa [A047384.P10593190463419592005.a] using h
  have hA3 : A047384.P10593190463419592005.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 3 < List.length ([0, 1, 5, 7] : List ℤ) by decide)
    simpa [A047384.P10593190463419592005.a] using h
  have hB0 : A047552.P10115877603424212066.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 6, 7, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 0 < List.length ([2, 6, 7, 10] : List ℤ) by decide)
    simpa [A047552.P10115877603424212066.a] using h
  have hB1 : A047552.P10115877603424212066.a 1 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 6, 7, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 1 < List.length ([2, 6, 7, 10] : List ℤ) by decide)
    simpa [A047552.P10115877603424212066.a] using h
  have hB2 : A047552.P10115877603424212066.a 2 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 6, 7, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 2 < List.length ([2, 6, 7, 10] : List ℤ) by decide)
    simpa [A047552.P10115877603424212066.a] using h
  have hB3 : A047552.P10115877603424212066.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 6, 7, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show 3 < List.length ([2, 6, 7, 10] : List ℤ) by decide)
    simpa [A047552.P10115877603424212066.a] using h
  have key : ∀ n : ℕ,
      (A047384.P10593190463419592005.a n +
        A047552.P10115877603424212066.a n = 5 * (n : ℤ) + 2) ∧
      (0 ≤ A047384.P10593190463419592005.a n) ∧
      (0 < A047552.P10115877603424212066.a n -
        A047384.P10593190463419592005.a n) ∧
      (3 ≤ n → A047384.P10593190463419592005.a n =
        A047384.P10593190463419592005.a (n - 3) + 7) ∧
      (3 ≤ n → A047552.P10115877603424212066.a n =
        A047552.P10115877603424212066.a (n - 3) + 8) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn4 : 4 ≤ n
      · obtain ⟨hsum1, hnn1, hD1, hgA1, hgB1⟩ := IH (n - 1) (by omega)
        obtain ⟨hsum3, hnn3, hD3, -, -⟩ := IH (n - 3) (by omega)
        obtain ⟨hsum4, hnn4, hD4, -, -⟩ := IH (n - 4) (by omega)
        have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
        have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [c1] at hsum1
        rw [c3] at hsum3
        rw [c4] at hsum4
        have hgA : A047384.P10593190463419592005.a (n - 1) =
            A047384.P10593190463419592005.a (n - 4) + 7 := by
          have hh := hgA1 (by omega)
          rwa [show n - 1 - 3 = n - 4 by omega] at hh
        have hgB : A047552.P10115877603424212066.a (n - 1) =
            A047552.P10115877603424212066.a (n - 4) + 8 := by
          have hh := hgB1 (by omega)
          rwa [show n - 1 - 3 = n - 4 by omega] at hh
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hArec n hn4, hBrec n hn4]
          linarith [hsum1, hsum3, hsum4]
        · rw [hArec n hn4]
          linarith [hgA, hnn3]
        · rw [hArec n hn4, hBrec n hn4]
          linarith [hgA, hgB, hD3]
        · intro _
          rw [hArec n hn4]
          linarith [hgA]
        · intro _
          rw [hBrec n hn4]
          linarith [hgB]
      · have hnlt : n < 4 := by omega
        interval_cases n <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
  intro n
  obtain ⟨hsum, hAnonneg, hDpos, -, -⟩ := key n
  have hBpos : 0 < A047552.P10115877603424212066.a n := by linarith
  have hAlt : A047384.P10593190463419592005.a n <
      A047552.P10115877603424212066.a n := by linarith
  have hnum : (((5 * n + 2 : ℕ) : ℤ)) =
      A047384.P10593190463419592005.a n +
        A047552.P10115877603424212066.a n := by
    push_cast
    exact hsum.symm
  simp only [A047384.P916660674046677791.a, SequenceMachineLib.memo_apply,
    A016873, A016873.P366335242068170250.a,
    A047552, A047384, Nat.add_sub_cancel]
  rw [hnum]
  have ht : Int.tmod (A047384.P10593190463419592005.a n + A047552.P10115877603424212066.a n) (A047552.P10115877603424212066.a n) = (A047384.P10593190463419592005.a n + A047552.P10115877603424212066.a n) % A047552.P10115877603424212066.a n := by
    apply Int.tmod_eq_emod_of_nonneg <;> linarith
  rw [ht, Int.add_emod_right, Int.emod_eq_of_lt hAnonneg hAlt]
