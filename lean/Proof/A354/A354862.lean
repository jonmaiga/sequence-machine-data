import Prog.A354.A3548
import Proof.Lib.IsInt

/-- A354862: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A354862.anchor (n : ℕ) :
    (A354862 (n + 1) : ℚ) = (Nat.factorial (n + 1) : ℚ) * (∑ d ∈ Nat.divisors (n + 1 : ℕ), (Nat.factorial (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat : ℚ) / (Nat.factorial d : ℚ)) := by
  have hz : ∃ z : ℤ, A354862.P392139479352196327.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A354862.P392139479352196327.a, A354862.P392139479352196327.f1, SequenceMachineLib.memo_apply]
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
                | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _))
                | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega))))
                | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega))
                | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega))
                | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega))
                | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega))
                | (norm_cast; convert Nat.factorial_mul_factorial_dvd_factorial_add _ _ using 2; omega)
                | (norm_cast; rw [sq]; convert Nat.factorial_mul_factorial_dvd_factorial_add _ _ using 2; omega)
                | exact Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _) (Nat.factorial_dvd_factorial (by omega)))
                | (norm_cast; exact dvd_trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _) (Nat.factorial_dvd_factorial (by omega)))
                | exact Nat.dvd_of_mem_divisors ‹_›
                | (norm_cast; (first | exact Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (by assumption)) | exact Nat.dvd_of_mem_divisors (by assumption)))
                | (apply Finset.dvd_sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega))))))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega))))))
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
  have e : A354862.P392139479352196327.a n = (Nat.factorial (n + 1) : ℚ) * (∑ d ∈ Nat.divisors (n + 1 : ℕ), (Nat.factorial (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat : ℚ) / (Nat.factorial d : ℚ)) := by first | (simp only [A354862.P392139479352196327.a, A354862.P392139479352196327.f1, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A354862, Nat.add_sub_cancel, hz, SequenceProof.IsInt.roundAway_cast]
