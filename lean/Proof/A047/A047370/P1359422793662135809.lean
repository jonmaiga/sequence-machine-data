import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A069705(abs(1-n))]` -/
theorem A047370.P1359422793662135809.correct : A047370.P1359422793662135809.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ha : ∀ k, P1359422793662135809.a k =
        (∑ j ∈ Finset.range (k + 1), ((2 ^ (|1 - (j : ℤ)|).toNat % 7 : ℕ) : ℤ)) := by
      intro k
      rfl
    have hb_eq : ∀ k, A047370 (k + 1) =
        A047370.P11008166849489389461.a k := by
      intro k
      rfl
    have hb0 : A047370.P11008166849489389461.a 0 = 2 := by
      have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
      show SequenceMachineLib.rec ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 2
      simpa using h
    have hb1 : A047370.P11008166849489389461.a 1 = 3 := by
      have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
      show SequenceMachineLib.rec ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 3
      simpa using h
    have hb2 : A047370.P11008166849489389461.a 2 = 5 := by
      have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
      show SequenceMachineLib.rec ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
      simpa using h
    have hb3 : A047370.P11008166849489389461.a 3 = 9 := by
      have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
      show SequenceMachineLib.rec ([2, 3, 5, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 9
      simpa using h
    have hb_rec : ∀ k, 4 ≤ k → A047370.P11008166849489389461.a k =
        A047370.P11008166849489389461.a (k - 1) +
          A047370.P11008166849489389461.a (k - 3) -
            A047370.P11008166849489389461.a (k - 4) := by
      intro k hk
      unfold A047370.P11008166849489389461.a
      rw [SequenceMachineLib.rec_of_le _ _
        (show ([2, 3, 5, 9] : List ℤ).length ≤ k by simpa using hk)]
      have h1 : k - 1 < k := by omega
      have h3 : k - 3 < k := by omega
      have h4 : k - 4 < k := by omega
      simp [h1, h3, h4]
    have habs : ∀ j : ℕ, 1 ≤ j → (|1 - (j : ℤ)|).toNat = j - 1 := by
      intro j hj
      have hcast : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
        rw [Nat.cast_sub hj]
        simp
      have heq : (1 : ℤ) - (j : ℤ) = -(((j - 1 : ℕ) : ℤ)) := by
        rw [hcast]
        ring
      rw [heq]
      simp
    by_cases hn : n < 4
    · interval_cases n <;> rw [ha, hb_eq] <;>
        norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
    · have hn4 : 4 ≤ n := by omega
      have e1 := ih (n - 1) (by omega)
      rw [hb_eq (n - 1)] at e1
      have e3 := ih (n - 3) (by omega)
      rw [hb_eq (n - 3)] at e3
      have e4 := ih (n - 4) (by omega)
      rw [hb_eq (n - 4)] at e4
      have hper_nat : 2 ^ (n - 1) % 7 = 2 ^ (n - 4) % 7 := by
        have h8 : 2 ^ (n - 1) = 2 ^ (n - 4) * 8 := by
          calc 2 ^ (n - 1) = 2 ^ ((n - 4) + 3) := by
                rw [show (n - 4) + 3 = n - 1 by omega]
            _ = 2 ^ (n - 4) * 2 ^ 3 := pow_add _ _ _
            _ = 2 ^ (n - 4) * 8 := by norm_num
        rw [h8]
        generalize 2 ^ (n - 4) = x
        omega
      have hper : ((2 ^ (|1 - (n : ℤ)|).toNat % 7 : ℕ) : ℤ) =
          ((2 ^ (|1 - ((n - 3 : ℕ) : ℤ)|).toNat % 7 : ℕ) : ℤ) := by
        rw [habs n (by omega), habs (n - 3) (by omega),
          show (n - 3) - 1 = n - 4 by omega, hper_nat]
      have hs1 : (∑ j ∈ Finset.range (n + 1), ((2 ^ (|1 - (j : ℤ)|).toNat % 7 : ℕ) : ℤ)) =
          (∑ j ∈ Finset.range n, ((2 ^ (|1 - (j : ℤ)|).toNat % 7 : ℕ) : ℤ)) +
            ((2 ^ (|1 - (n : ℤ)|).toNat % 7 : ℕ) : ℤ) :=
        Finset.sum_range_succ _ _
      have hs2 : (∑ j ∈ Finset.range (n - 2), ((2 ^ (|1 - (j : ℤ)|).toNat % 7 : ℕ) : ℤ)) =
          (∑ j ∈ Finset.range (n - 3), ((2 ^ (|1 - (j : ℤ)|).toNat % 7 : ℕ) : ℤ)) +
            ((2 ^ (|1 - ((n - 3 : ℕ) : ℤ)|).toNat % 7 : ℕ) : ℤ) := by
        rw [show n - 2 = (n - 3) + 1 by omega]
        exact Finset.sum_range_succ _ _
      rw [ha n, hb_eq n, hb_rec n hn4, ← e1, ← e3, ← e4, ha (n - 1), ha (n - 3),
        ha (n - 4), show n - 1 + 1 = n by omega, show n - 3 + 1 = n - 2 by omega,
        show n - 4 + 1 = n - 3 by omega, hs1, hs2, hper]
      ring
