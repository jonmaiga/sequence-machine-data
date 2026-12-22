import Prog.A332.A3326
import Proof.Lib.IsInt

/-- A332618: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A332618.anchor (n : ℕ) :
    (A332618 (n + 1) : ℚ) = ∑ d ∈ Nat.divisors (n + 1 : ℕ), (Int.lcm (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) / (Int.gcd (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) := by
  have hz : ∃ z : ℤ, A332618.P6641430668381378913.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A332618.P6641430668381378913.a, A332618.P6641430668381378913.f1, SequenceMachineLib.memo_apply]
    repeat' (first
      | exact SequenceProof.IsInt.intCast _
      | exact SequenceProof.IsInt.natCast _
      | exact SequenceProof.IsInt.ofNat _
      | exact SequenceProof.IsInt.zero
      | exact SequenceProof.IsInt.one
      | ((first
          | refine SequenceProof.IsInt.div _ _ (by norm_cast) (by norm_cast) ?_
          | refine SequenceProof.IsInt.mul_inv _ _ (by norm_cast) (by norm_cast) ?_
          | refine SequenceProof.IsInt.inv_mul _ _ (by norm_cast) (by norm_cast) ?_
          | refine SequenceProof.IsInt.mul_div _ _ _ (by norm_cast) (by norm_cast) (by norm_cast) ?_
          | refine SequenceProof.IsInt.div_mul _ _ _ (by norm_cast) (by norm_cast) (by norm_cast) ?_) <;> ((iterate 2 (try (first
            | ((repeat' (first
                | omega
                | decide
                | (norm_num; done)
                | exact Nat.dvd_of_mem_divisors ‹_›
                | (norm_cast; (first | exact Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (by assumption)) | exact Nat.dvd_of_mem_divisors (by assumption)))
                | exact dvd_trans (gcd_dvd_left _ _) (dvd_lcm_left _ _)
                | (norm_cast; exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
                | (apply Finset.dvd_sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done)))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done)))
                | apply dvd_add
                | apply dvd_sub
                | apply dvd_neg.mpr
                | apply Dvd.dvd.mul_right)) <;> done)
            | ((try simp only [Int.subNatNat_eq_coe]); push_cast)))) <;> done))
      | apply SequenceProof.IsInt.add
      | apply SequenceProof.IsInt.sub
      | (rw [Finset.mul_sum]; apply SequenceProof.IsInt.sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi))
      | (rw [Finset.sum_mul]; apply SequenceProof.IsInt.sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi))
      | apply SequenceProof.IsInt.mul
      | apply SequenceProof.IsInt.neg
      | apply SequenceProof.IsInt.pow
      | (apply SequenceProof.IsInt.sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi)))
  obtain ⟨z, hz⟩ := hz
  have e : A332618.P6641430668381378913.a n = ∑ d ∈ Nat.divisors (n + 1 : ℕ), (Int.lcm (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) / (Int.gcd (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) := by first | (simp only [A332618.P6641430668381378913.a, A332618.P6641430668381378913.f1, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A332618, Nat.add_sub_cancel, hz, SequenceProof.IsInt.roundAway_cast]
