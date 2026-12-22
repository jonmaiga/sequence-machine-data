import Prog.A305.A3054
import Proof.Lib.IsInt

/-- A305467: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A305467.anchor (n : ℕ) :
    (A305467 n : ℚ) = ∑ k ∈ Finset.range ((⌊(n : ℚ) / 2⌋ : ℤ) + 1).toNat, (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ) / (Nat.factorial k : ℚ) * (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℚ) * (n : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * ((-1) ^ k : ℚ) := by
  have hz : ∃ z : ℤ, A305467.P16360463703757136734.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A305467.P16360463703757136734.a, A305467.P16360463703757136734.f1, SequenceMachineLib.memo_apply]
    try simp only [SequenceProof.IsInt.floor_div_ofNat, Int.floor_div_natCast, Int.floor_natCast, Int.floor_intCast, Int.floor_add_natCast, Int.floor_add_intCast, Int.floor_add_one, Int.floor_add_ofNat, Int.floor_ofNat_add, Int.floor_sub_natCast, Int.floor_sub_one, Int.floor_sub_ofNat, Int.floor_ofNat, Int.floor_one, Int.floor_zero] at *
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
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring)
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring)
                | (norm_cast; apply Odd.nat_add_dvd_pow_add_pow; first | decide | (simp [Nat.odd_add, Nat.odd_pow, parity_simps]))
                | (induction n with
                    | zero => norm_num
                    | succ m ih => (simp only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *; omega))
                | exact dvd_pow_self _ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))
                | refine dvd_pow ?_ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))
                | (apply Finset.dvd_sum; intro i hi; (try have := Finset.mem_range.mp hi))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | exact (Nat.choose_pos (by omega)).ne' | (norm_num; done)))))
                | apply dvd_add
                | apply dvd_sub
                | apply dvd_neg.mpr
                | apply Dvd.dvd.mul_right)) <;> done)
            | ((try simp only [Int.subNatNat_eq_coe]); push_cast)))) <;> done))
      | apply SequenceProof.IsInt.add
      | apply SequenceProof.IsInt.sub
      | (rw [Finset.mul_sum]; apply SequenceProof.IsInt.sum; intro i hi; (try have := Finset.mem_range.mp hi))
      | (rw [Finset.sum_mul]; apply SequenceProof.IsInt.sum; intro i hi; (try have := Finset.mem_range.mp hi))
      | apply SequenceProof.IsInt.mul
      | apply SequenceProof.IsInt.neg
      | apply SequenceProof.IsInt.pow
      | (refine SequenceProof.IsInt.zpow _ ?_ ?_; focus ((first | omega | positivity | (have := SequenceProof.natCast_lt_two_pow n; omega) | (rw [Int.floor_nonneg]; apply div_nonneg <;> (try qify at *) <;> first | positivity | linarith | norm_num) | (rw [Int.floor_nonneg]; (try qify at *); first | positivity | linarith)); done))
      | (apply SequenceProof.IsInt.sum; intro i hi; (try have := Finset.mem_range.mp hi)))
  obtain ⟨z, hz⟩ := hz
  have e : A305467.P16360463703757136734.a n = ∑ k ∈ Finset.range ((⌊(n : ℚ) / 2⌋ : ℤ) + 1).toNat, (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ) / (Nat.factorial k : ℚ) * (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℚ) * (n : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * ((-1) ^ k : ℚ) := by first | (simp only [A305467.P16360463703757136734.a, A305467.P16360463703757136734.f1, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A305467, hz, SequenceProof.IsInt.roundAway_cast]
