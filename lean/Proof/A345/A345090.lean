import Prog.A345.A3450
import Proof.Lib.IsInt

/-- A345090: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A345090.anchor (n : ℕ) :
    (A345090 (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 1), (k + 1 : ℚ) ^ (⌊1 / (Nat.gcd (k + 1) (2 * (n + 1)) : ℚ)⌋ : ℤ) := by
  have hz : ∃ z : ℤ, A345090.P5504410458148093374.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A345090.P5504410458148093374.a, A345090.P5504410458148093374.f1, SequenceMachineLib.memo_apply]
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
                | exact dvd_trans (gcd_dvd_left _ _) (dvd_lcm_left _ _)
                | (norm_cast; exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring)
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring)
                | (norm_cast; apply Odd.nat_add_dvd_pow_add_pow; first | decide | (simp [Nat.odd_add, Nat.odd_pow, parity_simps]))
                | (induction n with
                    | zero => norm_num
                    | succ m ih => (simp only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *; omega))
                | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))
                | refine dvd_pow ?_ (by (first | omega | positivity | (norm_num; done)))
                | (apply Finset.dvd_sum; intro i hi; (try have := Finset.mem_range.mp hi))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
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
  have e : A345090.P5504410458148093374.a n = ∑ k ∈ Finset.range (n + 1), (k + 1 : ℚ) ^ (⌊1 / (Nat.gcd (k + 1) (2 * (n + 1)) : ℚ)⌋ : ℤ) := by first | (simp only [A345090.P5504410458148093374.a, A345090.P5504410458148093374.f1, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A345090, Nat.add_sub_cancel, hz, SequenceProof.IsInt.roundAway_cast]
