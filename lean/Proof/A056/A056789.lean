import Prog.A056.A0567
import Proof.Lib.IsInt

/-- A056789: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A056789.anchor (n : ℕ) :
    (A056789 (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 1), (Nat.lcm (k + 1) (n + 1) : ℚ) / (Nat.gcd (k + 1) (n + 1) : ℚ) := by
  have hz : ∃ z : ℤ, A056789.P7867040879895707829.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A056789.P7867040879895707829.a, A056789.P7867040879895707829.f1, SequenceMachineLib.memo_apply]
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
                | exact dvd_trans (gcd_dvd_left _ _) (dvd_lcm_left _ _)
                | (norm_cast; exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
                | (apply Finset.dvd_sum; intro i hi; (try have := Finset.mem_range.mp hi))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done)))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done)))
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
  have e : A056789.P7867040879895707829.a n = ∑ k ∈ Finset.range (n + 1), (Nat.lcm (k + 1) (n + 1) : ℚ) / (Nat.gcd (k + 1) (n + 1) : ℚ) := by first | (simp only [A056789.P7867040879895707829.a, A056789.P7867040879895707829.f1, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A056789, Nat.add_sub_cancel, hz, SequenceProof.IsInt.roundAway_cast]
