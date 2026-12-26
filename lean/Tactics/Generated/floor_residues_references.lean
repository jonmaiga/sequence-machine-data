-- Written by `sequencedb-tools lean` from Tactics/floor_residues_references.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `floor_residues_references` for a claim. -/
def Tactics.floor_residues_references (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"intro n
simp only [{sequence}, Nat.add_sub_cancel, Nat.add_sub_cancel_left, {definitions}, {references}, SequenceMachineLib.memo_apply]
fail_if_success fail_if_success (first | unfold Int.floor | unfold Int.ceil | unfold SequenceMachineLib.roundAway)
fail_if_success (first | unfold SequenceMachineLib.rec | unfold SequenceMachineLib.ogf | unfold Finset.sum | unfold Finset.prod | unfold SequenceMachineLib.nth)
have hq : ∀ z : ℤ, SequenceMachineLib.roundAway (z : ℚ) = z := by
  intro z; simp only [SequenceMachineLib.roundAway, Int.floor_intCast_add, ← Int.cast_neg]; norm_num
have hqn : ∀ m : ℕ, SequenceMachineLib.roundAway (m : ℚ) = m := by
  intro m; exact_mod_cast hq m
have hfd : ∀ (a : ℚ) (d : ℕ), ⌊a / (d : ℚ)⌋ = ⌊a⌋ / (d : ℤ) := fun a d => Int.floor_div_natCast a d
have hcd : ∀ (a : ℚ) (d : ℕ), ⌈a / (d : ℚ)⌉ = -((-⌈a⌉) / (d : ℤ)) := by
  intro a d; rw [← Int.floor_neg, ← hfd, neg_div, Int.floor_neg, neg_neg]
first
| first
  | (push_cast <;> ring_nf <;> norm_cast <;> simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe] <;> push_cast <;> ring_nf <;> omega)
| (obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 2 ∧ n = 2 * k + r := ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 2).symm⟩
   interval_cases r
   all_goals first
     | (push_cast <;> ring_nf <;> norm_cast <;> simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe] <;> push_cast <;> ring_nf <;> omega)
     | (push_cast <;> (try simp only [← Nat.cast_ofNat (R := ℚ)]) <;> simp only [hfd, hcd] <;> norm_cast <;> (try simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe]) <;> push_cast <;> ring_nf <;> omega)
     | ((try simp only [Nat.mul_add_mod, Nat.mul_mod_right]) <;> push_cast <;> ring_nf <;> (try simp only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℚ)]) <;> simp only [Int.floor_add_natCast, Int.floor_natCast_add, Int.ceil_add_natCast, Int.ceil_natCast_add, Int.floor_natCast, Int.ceil_natCast] <;> norm_num <;> (try ring_nf) <;> done))
| (obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
   interval_cases r
   all_goals first
     | (push_cast <;> ring_nf <;> norm_cast <;> simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe] <;> push_cast <;> ring_nf <;> omega)
     | (push_cast <;> (try simp only [← Nat.cast_ofNat (R := ℚ)]) <;> simp only [hfd, hcd] <;> norm_cast <;> (try simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe]) <;> push_cast <;> ring_nf <;> omega)
     | ((try simp only [Nat.mul_add_mod, Nat.mul_mod_right]) <;> push_cast <;> ring_nf <;> (try simp only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℚ)]) <;> simp only [Int.floor_add_natCast, Int.floor_natCast_add, Int.ceil_add_natCast, Int.ceil_natCast_add, Int.floor_natCast, Int.ceil_natCast] <;> norm_num <;> (try ring_nf) <;> done))
| (obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
   interval_cases r
   all_goals first
     | (push_cast <;> ring_nf <;> norm_cast <;> simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe] <;> push_cast <;> ring_nf <;> omega)
     | (push_cast <;> (try simp only [← Nat.cast_ofNat (R := ℚ)]) <;> simp only [hfd, hcd] <;> norm_cast <;> (try simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe]) <;> push_cast <;> ring_nf <;> omega)
     | ((try simp only [Nat.mul_add_mod, Nat.mul_mod_right]) <;> push_cast <;> ring_nf <;> (try simp only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℚ)]) <;> simp only [Int.floor_add_natCast, Int.floor_natCast_add, Int.ceil_add_natCast, Int.ceil_natCast_add, Int.floor_natCast, Int.ceil_natCast] <;> norm_num <;> (try ring_nf) <;> done))
| (obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ n = 6 * k + r := ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
   interval_cases r
   all_goals first
     | (push_cast <;> ring_nf <;> norm_cast <;> simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe] <;> push_cast <;> ring_nf <;> omega)
     | (push_cast <;> (try simp only [← Nat.cast_ofNat (R := ℚ)]) <;> simp only [hfd, hcd] <;> norm_cast <;> (try simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe]) <;> push_cast <;> ring_nf <;> omega)
     | ((try simp only [Nat.mul_add_mod, Nat.mul_mod_right]) <;> push_cast <;> ring_nf <;> (try simp only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℚ)]) <;> simp only [Int.floor_add_natCast, Int.floor_natCast_add, Int.ceil_add_natCast, Int.ceil_natCast_add, Int.floor_natCast, Int.ceil_natCast] <;> norm_num <;> (try ring_nf) <;> done))
| (obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 8 ∧ n = 8 * k + r := ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 8).symm⟩
   interval_cases r
   all_goals first
     | (push_cast <;> ring_nf <;> norm_cast <;> simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe] <;> push_cast <;> ring_nf <;> omega)
     | (push_cast <;> (try simp only [← Nat.cast_ofNat (R := ℚ)]) <;> simp only [hfd, hcd] <;> norm_cast <;> (try simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe]) <;> push_cast <;> ring_nf <;> omega)
     | ((try simp only [Nat.mul_add_mod, Nat.mul_mod_right]) <;> push_cast <;> ring_nf <;> (try simp only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℚ)]) <;> simp only [Int.floor_add_natCast, Int.floor_natCast_add, Int.ceil_add_natCast, Int.ceil_natCast_add, Int.floor_natCast, Int.ceil_natCast] <;> norm_num <;> (try ring_nf) <;> done))
| (obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r := ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
   interval_cases r
   all_goals first
     | (push_cast <;> ring_nf <;> norm_cast <;> simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe] <;> push_cast <;> ring_nf <;> omega)
     | (push_cast <;> (try simp only [← Nat.cast_ofNat (R := ℚ)]) <;> simp only [hfd, hcd] <;> norm_cast <;> (try simp only [Int.floor_natCast, Int.floor_intCast, Int.ceil_natCast, Int.ceil_intCast, hq, hqn, Int.subNatNat_eq_coe]) <;> push_cast <;> ring_nf <;> omega)
     | ((try simp only [Nat.mul_add_mod, Nat.mul_mod_right]) <;> push_cast <;> ring_nf <;> (try simp only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℚ)]) <;> simp only [Int.floor_add_natCast, Int.floor_natCast_add, Int.ceil_add_natCast, Int.ceil_natCast_add, Int.floor_natCast, Int.ceil_natCast] <;> norm_num <;> (try ring_nf) <;> done))"# c

register_sequence_tactic Tactics.floor_residues_references
