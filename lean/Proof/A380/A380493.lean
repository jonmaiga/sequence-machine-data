import Prog.A380.A3804
import Proof.Lib.IsInt

/-- A380493: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A380493.anchor (n : ℕ) :
    (A380493 n : ℚ) = (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n + 3) k : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ)) := by
  have hz : ∃ z : ℤ, A380493.P2456499570056099164.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A380493.P2456499570056099164.a, A380493.P2456499570056099164.f1, SequenceMachineLib.memo_apply]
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
                | (apply Finset.dvd_sum; intro i hi; (try have := Finset.mem_range.mp hi))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega))))))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply Int.natCast_dvd_natCast.mpr; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega)))) | (norm_cast; (first | exact Nat.dvd_factorial (by norm_num) (by omega) | exact Nat.factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial (by omega) | exact Nat.factorial_mul_factorial_dvd_factorial_add _ _ | exact Nat.succ_dvd_centralBinom _ | exact dvd_trans (show _ ∣ Nat.factorial 3 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 4 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial (by omega)) | exact dvd_trans (show _ ∣ Nat.factorial 6 by decide) (Nat.factorial_dvd_factorial (by omega))))))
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
      | (apply SequenceProof.IsInt.sum; intro i hi; (try have := Finset.mem_range.mp hi)))
  obtain ⟨z, hz⟩ := hz
  have e : A380493.P2456499570056099164.a n = (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n + 3) k : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ)) := by first | (simp only [A380493.P2456499570056099164.a, A380493.P2456499570056099164.f1, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A380493, hz, SequenceProof.IsInt.roundAway_cast]
