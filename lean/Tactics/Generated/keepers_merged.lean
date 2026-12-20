-- Written by `sequencedb-tools lean` from Tactics/keepers_merged.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `keepers_merged` for a claim. -/
def Tactics.keepers_merged (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"fail_if_success (intro n; simp only [{sequence}, Nat.add_sub_cancel, {definitions}, SequenceMachineLib.memo_apply]; first | unfold Int.floor | unfold Int.ceil | unfold SequenceMachineLib.roundAway | unfold Nat.factorization | unfold Nat.divisors | unfold Int.tmod | unfold SequenceMachineLib.triRow | unfold SequenceMachineLib.triCol | unfold Int.gcd | unfold Nat.gcd | unfold Int.land | unfold Int.xor | unfold SequenceMachineLib.valuation)
first
| (first
   | (intro n
      have hsq : ∀ k : ℕ, ((((k + 1) ^ 2 : ℕ) : ℤ) - ((k ^ 2 : ℕ) : ℤ)).toNat = 2 * k + 1 := by
        intro k; push_cast; ring_nf; omega
      have hra : ∀ z : ℤ, SequenceMachineLib.roundAway (z : ℚ) = z := by
        intro z; simp only [SequenceMachineLib.roundAway, Int.floor_intCast_add, ← Int.cast_neg]; norm_num
      have hpm : ∀ (s : List ℕ) (p q k : ℕ), 0 < q → (∀ x ∈ s, x < q) →
          SequenceMachineLib.rec s (fun n f => f (n - p) % q) k % q = SequenceMachineLib.rec s (fun n f => f (n - p) % q) k := by
        intro s p q k hq hs
        apply Nat.mod_eq_of_lt
        by_cases hk : k < s.length
        · rw [SequenceMachineLib.rec_of_lt _ _ hk]; exact hs _ (List.getElem_mem hk)
        · rw [SequenceMachineLib.rec_of_le _ _ (by omega)]; exact Nat.mod_lt _ hq
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n with
        | m + 7 =>
          have h1 := ih (m + 6) (by omega)
          have h2 := ih (m + 5) (by omega)
          have h3 := ih (m + 4) (by omega)
          have h4 := ih (m + 3) (by omega)
          have h5 := ih (m + 2) (by omega)
          have h6 := ih (m + 1) (by omega)
          simp only [{sequence}, {definitions}, SequenceMachineLib.memo_apply, hsq, hpm] at h1 h2 h3 h4 h5 h6 ⊢
          simp (disch := (first | (simp only [List.length_cons, List.length_nil]; omega) | decide)) only [hpm, {sequence}, {definitions}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_eq_lags, Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.sub_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, zero_add, add_zero, zero_mul, mul_one, Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.add_lt_add_iff_left, Nat.reduceLT, Nat.lt_add_right_iff_pos, Nat.ofNat_pos, ↓reduceIte, Nat.choose_succ_succ', Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_add, Nat.add_assoc, Nat.add_mod m, Nat.mod_mod, Nat.reduceMod, Nat.zero_mod] at h1 h2 h3 h4 h5 h6 ⊢
          all_goals push_cast at h1 h2 h3 h4 h5 h6 ⊢
          all_goals first | linarith | omega
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
          simp (disch := decide) only [{sequence}, {definitions}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, Finset.sum_range_succ, Finset.sum_range_zero, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reducePow, List.getElem_cons_succ, List.getElem_cons_zero, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceAbs, Int.reducePow, Int.reduceToNat, Int.reduceTMod, Int.reduceTDiv, Int.reduceDiv, Int.reduceMod, Int.reduceFDiv, Nat.cast_ofNat, ↓reduceIte, Nat.reduceLT]
          try norm_num [SequenceMachineLib.roundAway, Nat.choose_eq_zero_of_lt, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, Finset.sum_range_succ]
          try decide))"# c

register_sequence_tactic Tactics.keepers_merged
