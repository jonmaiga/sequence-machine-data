import Prog.A379.A3798
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Radical.NatInt

private theorem roundAway_natCast (c : ℕ) : SequenceMachineLib.roundAway (c : ℚ) = c := by
  simp only [SequenceMachineLib.roundAway, Nat.cast_nonneg, ↓reduceIte]
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

private theorem a000203_eq (n : ℕ) (hn : 1 ≤ n) :
    A000203 n = (ArithmeticFunction.sigma 1 n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [A000203, A000203.P15001602795509372896.a, A000203.P15001602795509372896.f1,
    ArithmeticFunction.sigma_one_apply]

private theorem a007947_eq (n : ℕ) (hn : 1 ≤ n) :
    A007947 n = ((UniqueFactorizationMonoid.radical n : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [A007947, A007947.P6860725317735988916.a, A007947.P6860725317735988916.f1,
    Nat.radical_eq_prod_primeFactors]

private theorem a173557_eq (n : ℕ) (hn : 1 ≤ n) :
    A173557 n = ∏ p ∈ n.primeFactors, ((p : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [A173557, A173557.P308518469657070908.a, A173557.P308518469657070908.f1]

private theorem a003557_eq (n : ℕ) (hn : 1 ≤ n) :
    A003557 n = ((n / UniqueFactorizationMonoid.radical n : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : UniqueFactorizationMonoid.radical (m + 1) ∣ m + 1 :=
    UniqueFactorizationMonoid.radical_dvd_self
  have hpos : 0 < UniqueFactorizationMonoid.radical (m + 1) :=
    Nat.pos_of_dvd_of_pos hd (by omega)
  simp only [A003557, A003557.P6364735403900941810.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel, a007947_eq (m + 1) (by omega), Int.cast_natCast]
  rw [show ((m : ℚ) + 1) / (UniqueFactorizationMonoid.radical (m + 1) : ℕ) =
      (((m + 1) / UniqueFactorizationMonoid.radical (m + 1) : ℕ) : ℚ) by
    rw [Nat.cast_div hd (Nat.cast_ne_zero.mpr hpos.ne')]; push_cast; ring]
  exact roundAway_natCast _

private theorem a000010_eq (n : ℕ) (hn : 1 ≤ n) :
    A000010 n = (Nat.totient n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [A000010, A000010.P4673923239450215316.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [a173557_eq _ (by omega), a003557_eq _ (by omega), Nat.totient_eq_div_primeFactors_mul,
    Nat.radical_eq_prod_primeFactors, mul_comm, Nat.cast_mul, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

private def psiN (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p + 1)

private theorem a001615_eq (n : ℕ) (hn : 1 ≤ n) :
    A001615 n = (psiN n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrad : UniqueFactorizationMonoid.radical (m + 1) = ∏ p ∈ (m + 1).primeFactors, p :=
    Nat.radical_eq_prod_primeFactors
  have hd : ∏ p ∈ (m + 1).primeFactors, p ∣ m + 1 := Nat.prod_primeFactors_dvd (m + 1)
  have hpos : 0 < ∏ p ∈ (m + 1).primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hsig : ArithmeticFunction.sigma 1 (∏ p ∈ (m + 1).primeFactors, p) =
      ∏ p ∈ (m + 1).primeFactors, (p + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_prod_of_prime _
      fun p hp => Nat.prime_of_mem_primeFactors hp]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [ArithmeticFunction.sigma_one_apply, hpp.divisors, Finset.sum_pair hpp.one_lt.ne, add_comm]
  have hval : A001615.P12078511981713404634.a m = (psiN (m + 1) : ℚ) := by
    simp only [A001615.P12078511981713404634.a, SequenceMachineLib.memo_apply,
      a007947_eq (m + 1) (by omega), hrad, Int.toNat_natCast, a000203_eq _ hpos, hsig, psiN]
    rw [Nat.cast_mul, Nat.cast_div hd (Nat.cast_ne_zero.mpr hpos.ne')]
    push_cast
    field_simp
  simp only [A001615, Nat.add_sub_cancel, hval, roundAway_natCast]

private theorem a008683_eq (n : ℕ) (hn : 1 ≤ n) :
    A008683 n = ArithmeticFunction.moebius n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [A008683, A008683.P10736294816071761024.a, A008683.P10736294816071761024.f1,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have pos : ∀ p ∈ (m + 1).primeFactors, 1 ≤ (m + 1).factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
  have term : ∀ p ∈ (m + 1).primeFactors, (-⌊1 / ((m + 1).factorization p : ℚ)⌋) =
      if (m + 1).factorization p = 1 then -1 else 0 := by
    intro p hp
    split_ifs with h
    · simp [h]
    · have h2 : (2 : ℚ) ≤ (m + 1).factorization p := by exact_mod_cast (by have := pos p hp; omega)
      have h0 : ⌊1 / ((m + 1).factorization p : ℚ)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        constructor
        · positivity
        · rw [div_lt_one (by linarith)]; linarith
      rw [h0, neg_zero]
  rw [Finset.prod_congr rfl term]
  by_cases hsq : Squarefree (m + 1)
  · have hone : ∀ p ∈ (m + 1).primeFactors, (m + 1).factorization p = 1 := fun p hp =>
      le_antisymm ((Nat.squarefree_iff_factorization_le_one (by omega)).mp hsq p) (pos p hp)
    rw [Finset.prod_congr rfl fun p hp => by rw [ite_eq_left (hone p hp)], Finset.prod_const,
      ArithmeticFunction.moebius_apply_of_squarefree hsq,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega)).mpr hsq,
      ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, ← Nat.primeFactors.eq_1]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    obtain ⟨p, hp⟩ : ∃ p, 1 < (m + 1).factorization p := by
      by_contra h
      push Not at h
      exact hsq ((Nat.squarefree_iff_factorization_le_one (by omega)).mpr h)
    have hpf : p ∈ (m + 1).primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    exact Finset.prod_eq_zero hpf (by rw [ite_eq_right (by omega)])

private def phiZ : ArithmeticFunction ℤ :=
  ⟨fun n => (Nat.totient n : ℤ), by simp⟩

private def muSqZ : ArithmeticFunction ℤ :=
  ⟨fun n => ArithmeticFunction.moebius n ^ 2, by simp⟩

private theorem isMultiplicative_phiZ : phiZ.IsMultiplicative := by
  refine ⟨by simp [phiZ], fun {m n} h => ?_⟩
  simp only [phiZ, ArithmeticFunction.coe_mk]
  exact_mod_cast Nat.totient_mul h

private theorem isMultiplicative_muSqZ : muSqZ.IsMultiplicative := by
  refine ⟨by simp [muSqZ], fun {m n} h => ?_⟩
  simp only [muSqZ, ArithmeticFunction.coe_mk]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, mul_pow]

private def convF : ArithmeticFunction ℤ := phiZ * muSqZ

private theorem isMultiplicative_convF : convF.IsMultiplicative :=
  isMultiplicative_phiZ.mul isMultiplicative_muSqZ

private def lhsAF : ArithmeticFunction ℤ :=
  ⟨fun k => convF (k ^ 2), by simp⟩

private theorem isMultiplicative_lhsAF : lhsAF.IsMultiplicative := by
  refine ⟨by simp [lhsAF, isMultiplicative_convF.map_one], fun {m n} h => ?_⟩
  simp only [lhsAF, ArithmeticFunction.coe_mk]
  rw [mul_pow, isMultiplicative_convF.map_mul_of_coprime (h.pow 2 2)]

private def rhsAF : ArithmeticFunction ℤ :=
  ⟨fun k => if k = 0 then 0 else (Nat.totient k : ℤ) * (psiN k : ℤ), by simp⟩

private theorem psiN_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    psiN (a * b) = psiN a * psiN b := by
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  have hdisj : Disjoint a.primeFactors b.primeFactors := h.disjoint_primeFactors
  have hda : ∏ p ∈ a.primeFactors, p ∣ a := Nat.prod_primeFactors_dvd a
  have hdb : ∏ p ∈ b.primeFactors, p ∣ b := Nat.prod_primeFactors_dvd b
  simp only [psiN, hpf, Finset.prod_union hdisj]
  rw [← Nat.div_mul_div_comm hda hdb]
  ring

private theorem isMultiplicative_rhsAF : rhsAF.IsMultiplicative := by
  refine ⟨by simp [rhsAF, psiN], fun {m n} h => ?_⟩
  simp only [rhsAF, ArithmeticFunction.coe_mk]
  by_cases hm : m = 0
  · simp [hm]
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [hm, hn, mul_eq_zero, or_self, ↓reduceIte]
      rw [Nat.totient_mul h, psiN_mul_of_coprime hm hn h]
      push_cast
      ring

private theorem lhsAF_eq_rhsAF_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    lhsAF (p ^ e) = rhsAF (p ^ e) := by
  have h2e : 0 < 2 * e := by omega
  have hconv : lhsAF (p ^ e) =
      ∑ d ∈ (p ^ (2 * e)).divisors, (Nat.totient (p ^ (2 * e) / d) : ℤ) *
        ArithmeticFunction.moebius d ^ 2 := by
    have hpow : (p ^ e) ^ 2 = p ^ (2 * e) := by rw [← pow_mul, mul_comm e 2]
    change (phiZ * muSqZ) ((p ^ e) ^ 2) = _
    rw [hpow, ArithmeticFunction.mul_apply]
    simp only [phiZ, muSqZ, ArithmeticFunction.coe_mk]
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y =>
      (Nat.totient x : ℤ) * ArithmeticFunction.moebius y ^ 2)]
  rw [hconv, Nat.divisors_prime_pow hp (2 * e)]
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ i ∈ Finset.range (2 * e + 1),
      (Nat.totient (p ^ (2 * e) / p ^ i) : ℤ) * ArithmeticFunction.moebius (p ^ i) ^ 2 =
      if i = 0 then (Nat.totient (p ^ (2 * e)) : ℤ)
      else if i = 1 then (Nat.totient (p ^ (2 * e - 1)) : ℤ)
      else 0 := by
    intro i _
    match i with
    | 0 => simp
    | 1 =>
      have hdiv : p ^ (2 * e) / p ^ 1 = p ^ (2 * e - 1) := Nat.pow_div (by omega) hp.pos
      rw [hdiv, pow_one, ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    | j + 2 =>
      have hnsq : ¬ Squarefree (p ^ (j + 2)) := by
        intro hsq
        have hpp : p * p ∣ p ^ (j + 2) := by
          rw [← sq]
          exact Nat.pow_dvd_pow p (by omega)
        exact hp.not_isUnit (hsq p hpp)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  rw [Finset.sum_congr rfl hterm]
  have hsum : (∑ i ∈ Finset.range (2 * e + 1),
      if i = 0 then (Nat.totient (p ^ (2 * e)) : ℤ)
      else if i = 1 then (Nat.totient (p ^ (2 * e - 1)) : ℤ)
      else 0) =
      (Nat.totient (p ^ (2 * e)) : ℤ) + (Nat.totient (p ^ (2 * e - 1)) : ℤ) := by
    have h1 : (1 : ℕ) ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (by omega)
    have h0 : (0 : ℕ) ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_add 0 1 (by norm_num) (by intro c _ hc; simp [hc.1, hc.2])
      (by intro h; exact absurd h0 h) (by intro h; exact absurd h1 h)]
    simp
  rw [hsum]
  rw [Nat.totient_prime_pow hp h2e, Nat.totient_prime_pow hp (by omega : 0 < 2 * e - 1)]
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  simp only [rhsAF, ArithmeticFunction.coe_mk, hpe_ne, ↓reduceIte,
    psiN, Nat.primeFactors_pow p he.ne', hp.primeFactors, Finset.prod_singleton]
  have hdiv_pe : p ^ e / p = p ^ (e - 1) := by
    simpa [pow_one] using Nat.pow_div he hp.pos
  rw [hdiv_pe, Nat.totient_prime_pow hp he]
  rw [show 2 * e - 1 = 2 * (e - 1) + 1 by omega,
      show 2 * (e - 1) + 1 - 1 = 2 * (e - 1) by omega]
  push_cast
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hsub, pow_succ, pow_mul]
  ring

private theorem lhsAF_eq_rhsAF : lhsAF = rhsAF := by
  ext n
  have h : ∀ m, lhsAF m = rhsAF m := fun m =>
    Nat.recOnPrimePow
      (by simp [lhsAF, rhsAF])
      (by simp [isMultiplicative_lhsAF.map_one, isMultiplicative_rhsAF.map_one])
      (fun a p k hp hpa hk ih => by
        have hcop : (p ^ k).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
        rw [isMultiplicative_lhsAF.map_mul_of_coprime hcop,
            isMultiplicative_rhsAF.map_mul_of_coprime hcop,
            ih, lhsAF_eq_rhsAF_prime_pow hp hk])
      m
  exact h n

private theorem a063659_eq_convF (m : ℕ) (hm : 1 ≤ m) :
    A063659 m = convF m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hsum_phi : ∑ d ∈ (r + 1).divisors, (Nat.totient ((r + 1) / d) : ℤ) = (r + 1 : ℤ) := by
    have h1 : ∑ d ∈ (r + 1).divisors, Nat.totient ((r + 1) / d) =
        ∑ d ∈ (r + 1).divisors, Nat.totient d := Nat.sum_div_divisors (r + 1) Nat.totient
    rw [← Nat.cast_sum, h1, Nat.sum_totient]
    push_cast; rfl
  have hconv : convF (r + 1) =
      ∑ d ∈ (r + 1).divisors, (Nat.totient ((r + 1) / d) : ℤ) *
        ArithmeticFunction.moebius d ^ 2 := by
    change (phiZ * muSqZ) (r + 1) = _
    rw [ArithmeticFunction.mul_apply]
    simp only [phiZ, muSqZ, ArithmeticFunction.coe_mk]
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y =>
      (Nat.totient x : ℤ) * ArithmeticFunction.moebius y ^ 2)]
  simp only [A063659, A063659.P17976112420004081821.a, A063658, A063658.P2835377320300210005.a,
    A063658.P2835377320300210005.f1, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have h658 : ∑ d ∈ (r + 1).divisors,
      A000010 (SequenceMachineLib.roundAway (((r : ℚ) + 1) / (d : ℚ))).toNat *
        (1 - A008683 d ^ 2) =
      ∑ d ∈ (r + 1).divisors, (Nat.totient ((r + 1) / d) : ℤ) *
        (1 - ArithmeticFunction.moebius d ^ 2) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    have hq_pos : 0 < (r + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) hd_pos
    rw [show ((r : ℚ) + 1) / (d : ℚ) = (((r + 1) / d : ℕ) : ℚ) by
      rw [Nat.cast_div hd.1 (Nat.cast_ne_zero.mpr hd_pos.ne')]; push_cast; rfl]
    rw [roundAway_natCast, Int.toNat_natCast, a000010_eq _ hq_pos, a008683_eq _ hd_pos]
  rw [h658, hconv, ← hsum_phi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem a063659_sq_eq (k : ℕ) (hk : 1 ≤ k) :
    A063659 (k ^ 2) = A007434 k := by
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  rw [a063659_eq_convF (k ^ 2) hk2]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) lhsAF_eq_rhsAF
  simp only [lhsAF, rhsAF, ArithmeticFunction.coe_mk, show k ≠ 0 by omega, ↓reduceIte] at h
  rw [h]
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  simp only [A007434, A007434.P3432859153295839493.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel, a000010_eq (r + 1) (by omega), a001615_eq (r + 1) (by omega)]

theorem A379832.P14917980056463370062.correct : A379832.P14917980056463370062.Spec := by
  intro n
  simp only [A379832.P14917980056463370062.a, A379832, A379832.P7411395680414309384.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have h374 : A374458 (n + 1) = A268335 (n + 1) ^ 2 := by
    simp [A374458, A374458.P2044124364577777506.a]
  have h268 : A268335 (n + 1) = ((A268335.P4274380777141590488.a n : ℕ) : ℤ) := by
    simp [A268335]
  have hpos : 1 ≤ A268335.P4274380777141590488.a n := by
    simp [A268335.P4274380777141590488.a]
  rw [h374, h268, ← Nat.cast_pow, Int.toNat_natCast, Int.toNat_natCast]
  exact a063659_sq_eq _ hpos
