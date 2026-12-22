import Prog.A168.A1685
import Proof.Lib.IsInt

/-- A168507: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A168507.anchor (n : ℕ) :
    (A168507 n : ℚ) = (n ^ 5 * (n ^ 10 + 1) : ℚ) / 2 := by
  have hz : ∃ z : ℤ, A168507.P10842348366847253685.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A168507.P10842348366847253685.a, SequenceMachineLib.memo_apply]
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + n % 2 := ⟨n / 2, (Nat.div_add_mod n 2).symm⟩
    have hr := Nat.mod_lt n (show 2 > 0 by norm_num)
    generalize n % 2 = r at hk hr
    interval_cases r <;> repeat' (first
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
                | (subst hk; push_cast; ring_nf; omega)
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring)
                | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring)
                | (norm_cast; apply Odd.nat_add_dvd_pow_add_pow; first | decide | (simp [Nat.odd_add, Nat.odd_pow, parity_simps]))
                | (induction n with
                    | zero => norm_num
                    | succ m ih => (simp only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at *; omega))
                | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))
                | refine dvd_pow ?_ (by (first | omega | positivity | (norm_num; done)))
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done) | (subst hk; push_cast; ring_nf; omega) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done) | (subst hk; push_cast; ring_nf; omega) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of; ring) | (apply SequenceProof.IsInt.dvd_pow_sub_one_of'; ring) | exact dvd_pow_self _ (by (first | omega | positivity | (norm_num; done)))))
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
  have e : A168507.P10842348366847253685.a n = (n ^ 5 * (n ^ 10 + 1) : ℚ) / 2 := by first | (simp only [A168507.P10842348366847253685.a, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A168507, hz, SequenceProof.IsInt.roundAway_cast]
