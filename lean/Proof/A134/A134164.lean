import Prog.A134.A1341
import Proof.Lib.IsInt

/-- A134164: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A134164.anchor (n : ℕ) :
    (A134164 (n + 4) : ℚ) = (8 * ((6 * (n + 4) ^ 2 : ℤ) - (37 * (n + 4) : ℤ) + 60) : ℚ) * (n + 4 : ℚ) ^ ((n : ℤ) - 3 : ℤ) * (Nat.factorial ((2 * (n + 4) : ℤ) - 7).toNat : ℚ) / (Nat.factorial n : ℚ) := by
  have hz : ∃ z : ℤ, A134164.P4949817403598902697.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A134164.P4949817403598902697.a, SequenceMachineLib.memo_apply]
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> exact SequenceProof.IsInt.of_floor (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · repeat' (first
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
                  | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring)
                  | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring)
                  | (norm_cast; apply Odd.nat_add_dvd_pow_add_pow; first | decide | (simp [Nat.odd_add, Nat.odd_pow, parity_simps]))
                  | (induction n with
                      | zero => norm_num
                      | succ m ih => (simp only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *; omega))
                  | exact dvd_pow_self _ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))
                  | refine dvd_pow ?_ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))
                  | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))))
                  | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))))
                  | apply dvd_add
                  | apply dvd_sub
                  | apply dvd_neg.mpr
                  | apply Dvd.dvd.mul_right)) <;> done)
              | ((try simp only [Int.subNatNat_eq_coe]); push_cast)))) <;> done))
        | apply SequenceProof.IsInt.add
        | apply SequenceProof.IsInt.sub
        | apply SequenceProof.IsInt.mul
        | apply SequenceProof.IsInt.neg
        | apply SequenceProof.IsInt.pow
        | (refine SequenceProof.IsInt.zpow _ ?_ ?_; focus ((first | omega | positivity | (have := SequenceProof.natCast_lt_two_pow n; omega)); done)))
  obtain ⟨z, hz⟩ := hz
  have e : A134164.P4949817403598902697.a n = (8 * ((6 * (n + 4) ^ 2 : ℤ) - (37 * (n + 4) : ℤ) + 60) : ℚ) * (n + 4 : ℚ) ^ ((n : ℤ) - 3 : ℤ) * (Nat.factorial ((2 * (n + 4) : ℤ) - 7).toNat : ℚ) / (Nat.factorial n : ℚ) := by first | (simp only [A134164.P4949817403598902697.a, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A134164, Nat.add_sub_cancel, hz, SequenceProof.IsInt.roundAway_cast]
