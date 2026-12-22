import Prog.A093.A0933
import Proof.Lib.IsInt

/-- A093353: the name formula, an integer by the lemmas of Proof/Lib/IsInt.lean. -/
theorem A093353.anchor (n : ℕ) :
    (A093353 n : ℚ) = (((n + n % 2) * (n + 1) : ℕ) : ℚ) / 2 := by
  have hz : ∃ z : ℤ, A093353.P5770451489536427532.a n = (z : ℚ) := by
    show SequenceProof.IsInt _
    simp only [A093353.P5770451489536427532.a, SequenceMachineLib.memo_apply]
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
                | (apply Dvd.dvd.mul_right; (first | omega | decide | (norm_num; done)))
                | (apply Dvd.dvd.mul_left; (first | omega | decide | (norm_num; done)))
                | apply dvd_add
                | apply dvd_sub
                | apply dvd_neg.mpr
                | apply Dvd.dvd.mul_right)) <;> done)
            | ((try simp only [Int.subNatNat_eq_coe]); push_cast)))) <;> done))
      | apply SequenceProof.IsInt.add
      | apply SequenceProof.IsInt.sub
      | apply SequenceProof.IsInt.mul
      | apply SequenceProof.IsInt.neg
      | apply SequenceProof.IsInt.pow)
  obtain ⟨z, hz⟩ := hz
  have e : A093353.P5770451489536427532.a n = (((n + n % 2) * (n + 1) : ℕ) : ℚ) / 2 := by first | (simp only [A093353.P5770451489536427532.a, SequenceMachineLib.memo_apply]; done) | rfl
  rw [← e, hz]
  simp only [A093353, hz, SequenceProof.IsInt.roundAway_cast]
