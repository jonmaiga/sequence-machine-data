import Prog.A125.A1255
import Proof.Lib.IsInt

/-- A125598: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A125598.anchor (n : ℕ) :
    (A125598 (n + 1) : ℚ) = (((n + 2) ^ n : ℤ) - 1 : ℚ) / (n + 1 : ℚ) := by
  have hz : ∃ z : ℤ, A125598.P11528141545182748958.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A125598.P11528141545182748958.a, SequenceMachineLib.memo_apply]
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
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring)
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring)
                | (norm_cast; apply Odd.nat_add_dvd_pow_add_pow; first | decide | (simp [Nat.odd_add, Nat.odd_pow, parity_simps]))
                | (induction n with
                    | zero => norm_num
                    | succ m ih => (simp only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *; omega))
                | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))
                | refine dvd_pow ?_ (by (first | omega | positivity | (norm_num; done)))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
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
  have e : A125598.P11528141545182748958.a n = (((n + 2) ^ n : ℤ) - 1 : ℚ) / (n + 1 : ℚ) := by first | (simp only [A125598.P11528141545182748958.a, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A125598, Nat.add_sub_cancel, hz, SequenceProof.IsInt.roundAway_cast]
