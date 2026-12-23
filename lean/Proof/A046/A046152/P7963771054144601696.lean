import Prog.A046.A0461

private theorem roundAway_pos_of_one_le {x : ℚ} (hx : 1 ≤ x) :
    0 < SequenceMachineLib.roundAway x := by
  have hx0 : 0 ≤ x := by linarith
  simp only [SequenceMachineLib.roundAway, hx0, ↓reduceIte]
  have h1 : (1 : ℤ) ≤ ⌊x + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  omega

theorem A046152.P7963771054144601696.correct : A046152.P7963771054144601696.Spec := by
  intro n
  have hrad_eq : A007947 (n + 1) = (∏ p ∈ (n + 1).primeFactors, p : ℕ) := by
    simp [A007947, A007947.P6860725317735988916.a, A007947.P6860725317735988916.f1]
  have hrad_pos_nat : 0 < ∏ p ∈ (n + 1).primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_le_nat : ∏ p ∈ (n + 1).primeFactors, p ≤ n + 1 :=
    Nat.le_of_dvd (Nat.succ_pos n) (Nat.prod_primeFactors_dvd (n + 1))
  have hrad_pos_q : (0 : ℚ) < (∏ p ∈ (n + 1).primeFactors, p : ℕ) := by
    exact_mod_cast hrad_pos_nat
  have hrad_le_q : ((∏ p ∈ (n + 1).primeFactors, p : ℕ) : ℚ) ≤ (n + 1 : ℚ) := by
    exact_mod_cast hrad_le_nat
  have h173_pos : 0 < A173557 (n + 1) := by
    simp only [A173557, A173557.P308518469657070908.a, A173557.P308518469657070908.f1,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3557_pos : 0 < A003557 (n + 1) := by
    simp only [A003557, A003557.P6364735403900941810.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel, hrad_eq]
    apply roundAway_pos_of_one_le
    push_cast
    rw [← Nat.cast_prod, one_le_div hrad_pos_q]
    exact hrad_le_q
  have h10_pos : 0 < A000010 (n + 1) := by
    simp only [A000010, A000010.P4673923239450215316.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    exact mul_pos h173_pos h3557_pos
  have h203_ge_one : 1 ≤ A000203 (∏ p ∈ (n + 1).primeFactors, p) := by
    obtain ⟨k, hk⟩ : ∃ k, ∏ p ∈ (n + 1).primeFactors, p = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hrad_pos_nat).symm⟩
    rw [hk]
    simp only [A000203, A000203.P15001602795509372896.a, A000203.P15001602795509372896.f1,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have hmem : 1 ∈ (k + 1).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero k⟩
    have hle : 1 ≤ ∑ d ∈ (k + 1).divisors, d :=
      Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    exact_mod_cast hle
  have h1615_pos : 0 < A001615 (n + 1) := by
    simp only [A001615, A001615.P12078511981713404634.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel, hrad_eq, Int.toNat_natCast]
    apply roundAway_pos_of_one_le
    push_cast
    rw [← Nat.cast_prod, one_le_div hrad_pos_q]
    have h1 : (1 : ℚ) ≤ (A000203 (∏ p ∈ (n + 1).primeFactors, p) : ℚ) := by
      exact_mod_cast h203_ge_one
    have h2 : (0 : ℚ) ≤ (n + 1 : ℚ) := by positivity
    nlinarith
  have h7434_ne : (A007434 (n + 1) : ℚ) ≠ 0 := by
    have h7434_pos : 0 < A007434 (n + 1) := by
      simp only [A007434, A007434.P3432859153295839493.a, SequenceMachineLib.memo_apply,
        Nat.add_sub_cancel]
      exact mul_pos h10_pos h1615_pos
    exact_mod_cast h7434_pos.ne'
  simp only [A046152.P7963771054144601696.a, SequenceMachineLib.memo_apply,
    A000252, A000252.P10509989210323719014.a,
    A000056, A000056.P18166110637332708364.a,
    A046152, A046152.P7809861723130686075.a,
    Nat.add_sub_cancel]
  push_cast
  field_simp [h7434_ne]
  ring
