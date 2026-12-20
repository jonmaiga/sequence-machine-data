-- Written by `sequencedb-tools lean` from Tactics/keepers_merged_references.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `keepers_merged_references` for a claim. -/
def Tactics.keepers_merged_references (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"first
| (intro n
   simp only [{sequence}, Nat.add_sub_cancel, Nat.add_sub_cancel_left, {definitions}, {references}, SequenceMachineLib.memo_apply]
   try push_cast
   first
     | with_implicit rfl
     | ring1
     | omega
     | (zify; ring1)
     | (congr 1 <;> omega)
     | (ring_nf; omega))
| (fail_if_success fail_if_success (intro n; simp only [{sequence}, Nat.add_sub_cancel, {definitions}, {references}, SequenceMachineLib.memo_apply]; first | rw [Int.tmod_def] | rw [Int.emod_def] | rw [Nat.mod_def])
   have hgen : ∀ (A B R : ℕ → ℤ),
       (∀ n : ℕ, A n - R n = B n * ((A 0 - R 0) / B 0
         + ((A 1 - R 1) / B 1 - (A 0 - R 0) / B 0 - ((A 2 - R 2) / B 2 - 2 * ((A 1 - R 1) / B 1) + (A 0 - R 0) / B 0) / 2) * (n : ℤ)
         + ((A 2 - R 2) / B 2 - 2 * ((A 1 - R 1) / B 1) + (A 0 - R 0) / B 0) / 2 * (n : ℤ) ^ 2)) →
       (∀ n, 0 ≤ A n) → (∀ n, 0 ≤ R n) → (∀ n, R n < B n) → ∀ n, Int.tmod (A n) (B n) = R n := by
     intro A B R hc ha hr hb n
     rw [Int.tmod_eq_emod_of_nonneg (ha n), Int.emod_def]
     have hb0 : 0 < B n := by linarith [hr n, hb n]
     generalize hQ : ((A 0 - R 0) / B 0
         + ((A 1 - R 1) / B 1 - (A 0 - R 0) / B 0 - ((A 2 - R 2) / B 2 - 2 * ((A 1 - R 1) / B 1) + (A 0 - R 0) / B 0) / 2) * (n : ℤ)
         + ((A 2 - R 2) / B 2 - 2 * ((A 1 - R 1) / B 1) + (A 0 - R 0) / B 0) / 2 * (n : ℤ) ^ 2) = Q at hc
     have hcn := hc n
     rw [hQ] at hcn
     have hd : A n / B n = Q := by
       rw [Int.ediv_eq_iff_of_pos hb0]
       constructor <;> nlinarith [hr n, hb n]
     rw [hd]; linarith
   intro n
   revert n
   simp only [{sequence}, Nat.add_sub_cancel, Nat.add_sub_cancel_left, {definitions}, {references}, SequenceMachineLib.memo_apply]
   try push_cast
   refine hgen _ _ _ ?_ ?_ ?_ ?_ <;> intro n <;> beta_reduce <;> (try push_cast) <;> have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
   · norm_num
     try ring_nf
   all_goals have h2 : (n : ℤ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
   all_goals have h23 : (2 : ℤ) ^ n ≤ 3 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
   all_goals have h35 : (3 : ℤ) ^ n ≤ 5 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
   all_goals have h57 : (5 : ℤ) ^ n ≤ 7 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
   all_goals first
     | positivity
     | (ring_nf; positivity)
     | (ring_nf; ring_nf at h2 h23 h35 h57; linarith)
     | nlinarith [hn, sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) + 1), mul_nonneg hn (sq_nonneg (n : ℤ)), pow_nonneg hn 4])
| (intro n
   have hq : ∀ c : ℤ, ∀ x y : ℤ, 0 ≤ x - y * c → x - y * c < y → x % y = x - y * c := by
     intro c x y h0 h1
     rw [show x % y = ((x - y * c) + y * c) % y by ring_nf, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
   simp only [{sequence}, Nat.add_sub_cancel, {definitions}, {references}, SequenceMachineLib.memo_apply]
   push_cast
   try simp (disch := first | positivity | omega) only [Int.tmod_eq_emod_of_nonneg]
   repeat (first
     | (rw [hq 0]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 1]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 2]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 3]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 4]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)])))
   try ring_nf
   try simp (disch := first | positivity | omega) only [Int.tmod_eq_emod_of_nonneg]
   repeat (first
     | (rw [hq 0]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 1]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 2]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 3]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]))
     | (rw [hq 4]; rotate_left; (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)]); (first | omega | positivity | nlinarith [sq_nonneg (n : ℤ), (Int.natCast_nonneg n : (0 : ℤ) ≤ n)])))
   first
   | done
   | (ring_nf; done)
   | omega
   | (ring_nf; omega)
   | (norm_num; done)
   | (norm_num; ring_nf; done))
| (fail_if_success (intro n; simp only [{sequence}, Nat.add_sub_cancel, {definitions}, {references}, SequenceMachineLib.memo_apply]; first | unfold Int.floor | unfold Int.ceil | unfold SequenceMachineLib.roundAway | unfold Nat.factorization | unfold Nat.divisors | unfold Int.tmod | unfold SequenceMachineLib.triRow | unfold SequenceMachineLib.triCol | unfold Int.gcd | unfold Nat.gcd | unfold Int.land | unfold Int.xor | unfold SequenceMachineLib.valuation)
   first
   | (first
      | (intro n
         have hsq : ∀ k : ℕ, ((((k + 1) ^ 2 : ℕ) : ℤ) - ((k ^ 2 : ℕ) : ℤ)).toNat = 2 * k + 1 := by
           intro k; push_cast; ring_nf; omega
         have hra : ∀ z : ℤ, SequenceMachineLib.roundAway (z : ℚ) = z := by
           intro z; simp only [SequenceMachineLib.roundAway, Int.floor_intCast_add, ← Int.cast_neg]; norm_num
         induction n using Nat.strong_induction_on with
         | _ n ih =>
           match n with
           | m + 5 =>
             have h1 := ih (m + 4) (by omega)
             have h2 := ih (m + 3) (by omega)
             have h3 := ih (m + 2) (by omega)
             have h4 := ih (m + 1) (by omega)
             simp only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, hsq] at h1 h2 h3 h4 ⊢
             simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_eq_lags, Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.sub_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, zero_add, add_zero, zero_mul, mul_one, Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.add_lt_add_iff_left, Nat.reduceLT, Nat.lt_add_right_iff_pos, Nat.ofNat_pos, ↓reduceIte, Nat.choose_succ_succ', Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_add, Nat.add_assoc, Nat.add_mod m, Nat.mod_mod, Nat.reduceMod, Nat.zero_mod] at h1 h2 h3 h4 ⊢
             all_goals push_cast at h1 h2 h3 h4 ⊢
             all_goals first | linarith | omega
           | 0 | 1 | 2 | 3 | 4 =>
             simp (disch := decide) only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, Finset.sum_range_succ, Finset.sum_range_zero, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reducePow, List.getElem_cons_succ, List.getElem_cons_zero, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceAbs, Int.reducePow, Int.reduceToNat, Int.reduceTMod, Int.reduceTDiv, Int.reduceDiv, Int.reduceMod, Int.reduceFDiv, Nat.cast_ofNat, ↓reduceIte, Nat.reduceLT]
             try norm_num [SequenceMachineLib.roundAway, Nat.choose_eq_zero_of_lt, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, Finset.sum_range_succ]
             try decide))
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
             simp only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, hsq, hpm] at h1 h2 h3 h4 h5 h6 ⊢
             simp (disch := (first | (simp only [List.length_cons, List.length_nil]; omega) | decide)) only [hpm, {sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_eq_lags, Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.sub_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, zero_add, add_zero, zero_mul, mul_one, Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.add_lt_add_iff_left, Nat.reduceLT, Nat.lt_add_right_iff_pos, Nat.ofNat_pos, ↓reduceIte, Nat.choose_succ_succ', Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_add, Nat.add_assoc, Nat.add_mod m, Nat.mod_mod, Nat.reduceMod, Nat.zero_mod] at h1 h2 h3 h4 h5 h6 ⊢
             all_goals push_cast at h1 h2 h3 h4 h5 h6 ⊢
             all_goals first | linarith | omega
           | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
             simp (disch := decide) only [{sequence}, {definitions}, {references}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, Finset.sum_range_succ, Finset.sum_range_zero, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reducePow, List.getElem_cons_succ, List.getElem_cons_zero, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceAbs, Int.reducePow, Int.reduceToNat, Int.reduceTMod, Int.reduceTDiv, Int.reduceDiv, Int.reduceMod, Int.reduceFDiv, Nat.cast_ofNat, ↓reduceIte, Nat.reduceLT]
             try norm_num [SequenceMachineLib.roundAway, Nat.choose_eq_zero_of_lt, SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le, SequenceMachineLib.ogf_zero, SequenceMachineLib.ogf_succ, Finset.sum_range_succ]
             try decide)))"# c

register_sequence_tactic Tactics.keepers_merged_references
