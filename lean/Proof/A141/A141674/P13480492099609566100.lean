import Prog.A141.A1416

open SequenceMachineLib

private lemma triRow_spec (n : ℕ) :
    triRow n * (triRow n + 1) / 2 ≤ n ∧ n < (triRow n + 1) * (triRow n + 2) / 2 := by
  set s := Nat.sqrt (8 * n + 1)
  have hs1 : s * s ≤ 8 * n + 1 := Nat.sqrt_le (8 * n + 1)
  have hs2 : 8 * n + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * n + 1)
  set r := (s - 1) / 2
  have hs_pos : 1 ≤ s := by
    by_contra h
    push Not at h
    have hs0 : s = 0 := by omega
    rw [hs0] at hs2
    omega
  have hr1 : 2 * r + 1 ≤ s := by omega
  have hr2 : s ≤ 2 * r + 2 := by omega
  have hlow : (2 * r + 1) * (2 * r + 1) ≤ 8 * n + 1 := by
    calc (2 * r + 1) * (2 * r + 1) ≤ s * s := Nat.mul_le_mul hr1 hr1
    _ ≤ 8 * n + 1 := hs1
  have hhigh : 8 * n + 1 < (2 * r + 3) * (2 * r + 3) := by
    calc 8 * n + 1 < (s + 1) * (s + 1) := hs2
    _ ≤ (2 * r + 3) * (2 * r + 3) := Nat.mul_le_mul (by omega) (by omega)
  have he1 : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
  have he2 : 2 ∣ (r + 1) * (r + 2) := Nat.even_mul_succ_self (r + 1) |>.two_dvd
  change r * (r + 1) / 2 ≤ n ∧ n < (r + 1) * (r + 2) / 2
  constructor
  · have : 4 * (r * (r + 1)) ≤ 8 * n := by nlinarith
    omega
  · have : 8 * n < 4 * ((r + 1) * (r + 2)) := by nlinarith
    omega

private lemma triCol_le (n : ℕ) : triCol n ≤ triRow n := by
  have ⟨h1, h2⟩ := triRow_spec n
  have he1 : 2 ∣ triRow n * (triRow n + 1) := Nat.even_mul_succ_self _ |>.two_dvd
  have hdiff : (triRow n + 1) * (triRow n + 2) = triRow n * (triRow n + 1) + 2 * (triRow n + 1) := by ring
  unfold triCol
  omega

private lemma tri_index_eq (n : ℕ) : Nat.choose (triRow n + 1) 2 + triCol n = n := by
  have ⟨h1, _⟩ := triRow_spec n
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (triRow n + 1) (triRow n)]
  unfold triCol
  omega

private lemma triRow_col_of_eq (r c : ℕ) (hc : c ≤ r) :
    triRow (r * (r + 1) / 2 + c) = r ∧ triCol (r * (r + 1) / 2 + c) = c := by
  set m := r * (r + 1) / 2 + c
  have he1 : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
  have hdiff : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
  have h1 : (2 * r + 1) * (2 * r + 1) ≤ 8 * m + 1 := by
    have : r * (r + 1) ≤ 2 * m := by omega
    nlinarith
  have h2 : 8 * m + 1 < (2 * r + 3) * (2 * r + 3) := by
    have : 2 * m < (r + 1) * (r + 2) := by omega
    nlinarith
  have hs1 : 2 * r + 1 ≤ Nat.sqrt (8 * m + 1) := Nat.le_sqrt.mpr h1
  have hs2 : Nat.sqrt (8 * m + 1) < 2 * r + 3 := Nat.sqrt_lt.mpr h2
  have hrow : triRow m = r := by
    unfold triRow
    omega
  refine ⟨hrow, ?_⟩
  unfold triCol
  rw [hrow]
  omega

private lemma a010766_prog_eq (n : ℕ) :
    A010766.P11453468820107384037.a n = (triRow n + 1) / (triCol n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold A010766.P11453468820107384037.a
    by_cases hn : n = 0
    · subst hn
      rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
      have hr : triRow 0 = 0 := by decide
      have hc : triCol 0 = 0 := by decide
      simp [hr, hc]
    · have hlen : ([1] : List ℕ).length ≤ n := by simp; omega
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      change 1 + triAt (fun i => if i < n then A010766.P11453468820107384037.a i else 0)
        ((triRow n : ℤ) - (triCol n + 1 : ℤ)) (triCol n : ℤ) = (triRow n + 1) / (triCol n + 1)
      have hcr : triCol n ≤ triRow n := triCol_le n
      unfold triAt
      split_ifs with h
      · set r' : ℕ := ((triRow n : ℤ) - (triCol n + 1 : ℤ)).toNat
        have hr'_eq : r' + (triCol n + 1) = triRow n := by omega
        have hc_le : triCol n ≤ r' := by omega
        have hc_toNat : (triCol n : ℤ).toNat = triCol n := by omega
        rw [hc_toNat]
        set m := r' * (r' + 1) / 2 + triCol n
        have hm_lt : m < n := by
          have ⟨hlo, _⟩ := triRow_spec n
          have he1 : 2 ∣ r' * (r' + 1) := Nat.even_mul_succ_self r' |>.two_dvd
          have he2 : 2 ∣ triRow n * (triRow n + 1) := Nat.even_mul_succ_self _ |>.two_dvd
          have hmul : r' * (r' + 1) + 2 * triCol n < triRow n * (triRow n + 1) := by
            have hr'_lt : r' + 1 ≤ triRow n := by omega
            nlinarith
          omega
        simp only [hm_lt, ↓reduceIte]
        rw [ih m hm_lt]
        have ⟨hrm, hcm⟩ := triRow_col_of_eq r' (triCol n) hc_le
        rw [hrm, hcm]
        have hadd : r' + 1 + (triCol n + 1) = triRow n + 1 := by omega
        rw [← hadd, Nat.add_div_right _ (Nat.succ_pos _), Nat.add_comm]
      · have hlt : triRow n + 1 < 2 * (triCol n + 1) := by omega
        have hdiv : (triRow n + 1) / (triCol n + 1) = 1 := by
          rw [Nat.div_eq_of_lt_le (by omega) hlt]
        omega

theorem A141674.P13480492099609566100.correct : A141674.P13480492099609566100.Spec := by
  intro n
  unfold A141674.P13480492099609566100.a A141674 A141674.P14837374436825239815.a
  unfold A130277 A130277.P17789943246936097041.a
  unfold A126988 A126988.P10495976212542895606.a
  unfold A234575 A234575.P14529585527392317832.a
  simp only [SequenceMachineLib.memo, Nat.add_sub_cancel, tri_index_eq n]
  rw [show A051731 (n + 1) * A000005 (triRow n + 1) *
        (⌊(triRow n + 1 : ℚ) / (triCol n + 1 : ℚ)⌋ + (((triRow n + 1) % (triCol n + 1) : ℕ) : ℤ)) =
      A000005 (triRow n + 1) * (A051731 (n + 1) *
        (⌊(triRow n + 1 : ℚ) / (triCol n + 1 : ℚ)⌋ + (((triRow n + 1) % (triCol n + 1) : ℕ) : ℤ))) by ring]
  congr 1
  unfold A051731 A051731.P11318043630102858095.a
  unfold A000007 A000007.P6599383543502402472.a
  unfold A048158 A048158.P1757030368331788429.a
  simp only [SequenceMachineLib.memo, Nat.add_sub_cancel, Int.toNat_natCast]
  by_cases hd : (triRow n + 1) % (triCol n + 1) = 0
  · rw [hd]
    simp only [pow_zero, Nat.cast_one, one_mul, mul_one, Nat.cast_zero, add_zero]
    unfold A010766
    simp only [Nat.add_sub_cancel, a010766_prog_eq n]
    have hdvd : (triCol n + 1) ∣ (triRow n + 1) := Nat.dvd_of_mod_eq_zero hd
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : (triCol n + 1 : ℚ) ≠ 0 := by positivity
    have hrat : (triRow n + 1 : ℚ) / (triCol n + 1 : ℚ) = (q : ℚ) := by
      have hq' : (triRow n + 1 : ℚ) = (triCol n + 1 : ℚ) * (q : ℚ) := by
        have := congrArg (fun k : ℕ => (k : ℚ)) hq
        push_cast at this
        exact this
      rw [hq', mul_div_cancel_left₀ _ hq_pos]
    have hnat : (triRow n + 1) / (triCol n + 1) = q := by
      rw [hq, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    rw [hrat, hnat, Int.floor_natCast]
  · rw [zero_pow hd]
    simp
