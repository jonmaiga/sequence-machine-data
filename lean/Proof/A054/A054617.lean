import Prog.A054.A0546
import Proof.Lib.IsInt

/-- A054617: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A054617.anchor (n : ℕ) :
    (A054617 n : ℝ) = ∑ d ∈ Nat.divisors n, (A000010 d : ℝ) * (10 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ) := by
  have hz : ∃ z : ℤ, A054617.P11625102593584214526.a n = (z : ℝ) := by
    show SequenceProof.IsInt _
    simp only [A054617.P11625102593584214526.a, A054617.P11625102593584214526.f1, SequenceMachineLib.memo_apply]
    try simp only [Rat.cast_natCast, Rat.cast_intCast]
    repeat' (first
      | exact SequenceProof.IsInt.intCast _
      | exact SequenceProof.IsInt.natCast _
      | exact SequenceProof.IsInt.ofNat _
      | exact SequenceProof.IsInt.zero
      | exact SequenceProof.IsInt.one
      | (refine SequenceProof.IsInt.rpow_div _ _ ?_ ?_; focus ((repeat' (first
            | omega
            | decide
            | (norm_num; done)
            | exact Nat.dvd_of_mem_divisors ‹_›
            | (norm_cast; (first | exact Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (by assumption)) | exact Nat.dvd_of_mem_divisors (by assumption)))
            | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring)
            | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring)
            | (norm_cast; apply Odd.nat_add_dvd_pow_add_pow; first | decide | (simp [Nat.odd_add, Nat.odd_pow, parity_simps]))
            | (induction n with
                | zero => norm_num
                | succ m ih => (simp only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *; omega))
            | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))
            | refine dvd_pow ?_ (by (first | omega | positivity | (norm_num; done)))
            | (apply Finset.dvd_sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi))
            | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
            | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
            | apply dvd_add
            | apply dvd_sub
            | apply dvd_neg.mpr
            | apply Dvd.dvd.mul_right)) <;> done))
      | refine SequenceProof.IsInt.rpow_natCast _ ?_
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
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring)
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring)
                | (norm_cast; apply Odd.nat_add_dvd_pow_add_pow; first | decide | (simp [Nat.odd_add, Nat.odd_pow, parity_simps]))
                | (induction n with
                    | zero => norm_num
                    | succ m ih => (simp only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *; omega))
                | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))
                | refine dvd_pow ?_ (by (first | omega | positivity | (norm_num; done)))
                | (apply Finset.dvd_sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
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
      | (refine SequenceProof.IsInt.zpow _ ?_ ?_; focus ((first | omega | positivity | (have := SequenceProof.natCast_lt_two_pow n; omega)); done))
      | (apply SequenceProof.IsInt.sum; intro i hi; (try have := Nat.divisor_le hi); (try have := Nat.pos_of_mem_divisors hi)))
  obtain ⟨z, hz⟩ := hz
  have e : A054617.P11625102593584214526.a n = ∑ d ∈ Nat.divisors n, (A000010 d : ℝ) * (10 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ) := by first | (simp only [A054617.P11625102593584214526.a, A054617.P11625102593584214526.f1, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A054617, hz, SequenceProof.IsInt.roundAway_cast]
