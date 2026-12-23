import Prog.A069.A0692
import Proof.A000.A000005
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open SequenceMachineLib


/-! The square divisors of `m` are the squares of the divisors of `A000188 m`, the largest `k` with
`k² ∣ m`. `τ(d)` is odd exactly when `d` is a square, so
`(1 - (-1)^{τ(d)}) / 2` keeps the square root of each square divisor and drops the rest. The sum of
those square roots is `σ(A000188 m)`. -/

private theorem valuation_sq (l p : ℕ) (hp : p.Prime) :
    SequenceMachineLib.valuation l (p ^ 2) = l.factorization p / 2 := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rw [SequenceMachineLib.valuation]
    split_ifs with h
    · obtain ⟨-, hl, hd⟩ := h
      have h2 : 2 ≤ l.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
      rw [ih (l / p ^ 2) (Nat.div_lt_self hl (Nat.one_lt_pow two_ne_zero hp.one_lt)),
        Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_pow, Finsupp.smul_apply,
        hp.factorization_self, smul_eq_mul]
      omega
    · push Not at h
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      · have : ¬ 2 ≤ l.factorization p := fun h2 =>
          h (Nat.le_self_pow two_ne_zero p |>.trans' hp.two_le) hl
            ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
        omega

private theorem factorization_prod_pow (n : ℕ) (f : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ n.primeFactors, p ^ f p).factorization q = if q ∈ n.primeFactors then f q else 0 := by
  rw [Nat.factorization_prod fun p hp => (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne',
    Finset.sum_apply']
  have term : ∀ p ∈ n.primeFactors, (p ^ f p).factorization q = if p = q then f p else 0 := by
    intro p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl term, Finset.sum_ite_eq']

private def squarePart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)

private theorem squarePart_factorization (m : ℕ) (q : ℕ) :
    (squarePart m).factorization q = m.factorization q / 2 := by
  rw [squarePart, factorization_prod_pow]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), Nat.zero_div]

private theorem squarePart_ne_zero (m : ℕ) : squarePart m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  exact (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'

private theorem A000188_eq (n : ℕ) (hn : 1 ≤ n) :
    A000188 n = (squarePart n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [A000188, A000188.P18128357374562736993.a, A000188.P18128357374562736993.f1,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel, squarePart]
  apply congrArg Nat.cast
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [valuation_sq _ _ (Nat.prime_of_mem_primeFactors hp)]

private theorem dvd_squarePart_iff {m t : ℕ} (hm : m ≠ 0) (ht : t ≠ 0) :
    t ∣ squarePart m ↔ t ^ 2 ∣ m := by
  rw [← Nat.factorization_le_iff_dvd ht (squarePart_ne_zero m),
    ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 ht) hm]
  constructor
  · intro h p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hp := h p
    rw [squarePart_factorization] at hp
    omega
  · intro h p
    have hp := h p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
    rw [squarePart_factorization]
    omega

private theorem odd_prod_iff {s : Finset ℕ} {f : ℕ → ℕ} :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction with
  | empty =>
    constructor
    · intro _ i hi
      exact (Finset.notMem_empty i hi).elim
    · intro _
      rw [Finset.prod_empty, Nat.odd_iff]
      decide
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih]
    constructor
    · rintro ⟨ha', hs⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha'
      · exact hs i hi
    · intro h
      exact ⟨h a (Finset.mem_insert_self a s), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

private theorem odd_card_divisors_iff_square {n : ℕ} (hn : n ≠ 0) :
    Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.card_divisors hn, Nat.isSquare_iff_even_factorization]
  constructor
  · intro h p hp
    by_cases hdiv : p ∣ n
    · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn⟩
      have hodd : Odd (n.factorization p + 1) := (odd_prod_iff.mp h) p hmem
      rw [Nat.odd_iff] at hodd
      rw [Nat.even_iff]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
      exact ⟨0, rfl⟩
  · intro h
    refine odd_prod_iff.mpr fun p hp => ?_
    have he : Even (n.factorization p) := h p (Nat.prime_of_mem_primeFactors hp)
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega

private theorem tau_card (d : ℕ) (hd : 1 ≤ d) :
    A000005 d = (d.divisors.card : ℤ) := by
  rw [A000005.anchor d hd, ArithmeticFunction.sigma_zero_apply]

private theorem neg_one_tau (d : ℕ) (hd : 1 ≤ d) :
    ((-1 : ℚ) : ℝ) ^ (A000005 d) = if IsSquare d then -1 else 1 := by
  rw [tau_card d hd, zpow_natCast]
  have hbase : ((-1 : ℚ) : ℝ) = -1 := by norm_num
  rw [hbase]
  by_cases hsq : IsSquare d
  · have hodd : Odd d.divisors.card := (odd_card_divisors_iff_square (by omega)).mpr hsq
    simp [hsq, Odd.neg_one_pow hodd]
  · have heven : Even d.divisors.card :=
      Nat.not_odd_iff_even.mp ((odd_card_divisors_iff_square (by omega)).not.mpr hsq)
    simp [hsq, Even.neg_one_pow heven]

private noncomputable def term (d : ℕ) : ℝ :=
  (d : ℝ) ^ ((1 : ℚ) / 2 : ℝ) * (1 - (-1 : ℚ) ^ (A000005 d : ℤ) : ℝ) / 2

private theorem term_eq (d : ℕ) (hd : 1 ≤ d) :
    term d = if IsSquare d then Real.sqrt (d : ℝ) else 0 := by
  rw [term, neg_one_tau d hd]
  by_cases hsq : IsSquare d
  · rw [ite_eq_left hsq, ite_eq_left hsq]
    have hcoeff : (1 - (-1 : ℝ)) = 2 := by norm_num
    have hexp : ((1 : ℚ) / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hcoeff, hexp, ← Real.sqrt_eq_rpow]
    ring
  · rw [ite_eq_right hsq, ite_eq_right hsq]
    rw [sub_self, mul_zero, zero_div]

private theorem term_sq {t : ℕ} (ht : t ≠ 0) : term (t ^ 2) = (t : ℝ) := by
  have hd : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t (Nat.one_le_iff_ne_zero.mpr ht)
  rw [term_eq _ hd]
  have hsq : IsSquare (t ^ 2) := IsSquare.sq t
  simp only [hsq, ite_true]
  have hcast : ((t ^ 2 : ℕ) : ℝ) = (t : ℝ) ^ 2 := by push_cast; ring
  rw [hcast, Real.sqrt_sq (Nat.cast_nonneg t)]

private theorem sigma_eq (k : ℕ) (hk : 1 ≤ k) :
    A000203 k = ∑ d ∈ k.divisors, (d : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [A000203, A000203.P15001602795509372896.a, A000203.P15001602795509372896.f1,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact Nat.cast_sum (m + 1).divisors (fun d => d)

private theorem sum_term_eq_sigma (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, term d = ∑ t ∈ (squarePart m).divisors, (t : ℝ) := by
  let sq := m.divisors.filter fun d => IsSquare d
  have hzero : ∀ d ∈ m.divisors, d ∉ sq → term d = 0 := by
    intro d hd hnot
    have hd1 : 1 ≤ d := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro hd0
      have : m = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ Nat.dvd_of_mem_divisors hd)
      omega
    have hns : ¬ IsSquare d := by simpa [sq, hd] using hnot
    rw [term_eq d hd1, ite_eq_right hns]
  rw [(Finset.sum_subset (Finset.filter_subset _ _) hzero).symm]
  symm
  refine Finset.sum_bij' (fun t _ => t ^ 2) (fun d _ => Nat.sqrt d)
    ?memI ?memJ ?leftInv ?rightInv ?hval
  · intro t ht
    have ht0 : t ≠ 0 := by
      intro ht0
      have : squarePart m = 0 := Nat.eq_zero_of_zero_dvd (ht0 ▸ Nat.dvd_of_mem_divisors ht)
      exact squarePart_ne_zero m this
    have hsq : IsSquare (t ^ 2) := IsSquare.sq t
    have hdiv : t ^ 2 ∣ m := (dvd_squarePart_iff (by omega) ht0).mp (Nat.dvd_of_mem_divisors ht)
    simpa [sq, hsq] using (Nat.mem_divisors.mpr ⟨hdiv, by omega⟩)
  · intro d hd
    have hd1 : 1 ≤ d := by
      have hmem : d ∈ m.divisors := Finset.mem_filter.mp hd |>.1
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro hd0
      have : m = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ Nat.dvd_of_mem_divisors hmem)
      omega
    have hsq : IsSquare d := (Finset.mem_filter.mp hd).2
    obtain ⟨t, ht⟩ := hsq.exists_sq
    have ht0 : t ≠ 0 := by
      intro h
      simp [h, pow_two] at ht
      omega
    have hdiv : t ∣ squarePart m :=
      (dvd_squarePart_iff (by omega) ht0).mpr (by
        have hmem : d ∈ m.divisors := (Finset.mem_filter.mp hd).1
        rw [← ht]
        exact Nat.dvd_of_mem_divisors hmem)
    have hsqrt : Nat.sqrt d = t := by
      rw [ht, Nat.sqrt_eq']
    simpa [hsqrt] using Nat.mem_divisors.mpr ⟨hdiv, squarePart_ne_zero m⟩
  · intro t ht
    exact Nat.sqrt_eq' t
  · intro d hd
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hd).2.exists_sq
    rw [ht, Nat.sqrt_eq']
  · intro t ht
    have ht0 : t ≠ 0 := by
      intro ht0
      have : squarePart m = 0 := Nat.eq_zero_of_zero_dvd (ht0 ▸ Nat.dvd_of_mem_divisors ht)
      exact squarePart_ne_zero m this
    exact (term_sq ht0).symm

/-- `∑{d}[n+1, #^(1/2)*(1-(-1)^A000005(#))/2]` -/
theorem A069290.P3669468696701540193.correct :
    A069290.P3669468696701540193.Spec := by
  intro n
  have hm : 1 ≤ n + 1 := by omega
  simp only [A069290.P3669468696701540193.a, A069290.P3669468696701540193.f1,
    SequenceMachineLib.memo_apply]
  change ∑ d ∈ Nat.divisors (n + 1), term d = (A069290 (n + 1) : ℝ)
  rw [sum_term_eq_sigma (n + 1) hm]
  have h188 : A000188 (n + 1) = (squarePart (n + 1) : ℤ) := A000188_eq _ hm
  have hcanon : A069290 (n + 1) = A000203 (squarePart (n + 1)) := by
    simp only [A069290, A069290.P6266587800206818294.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel, h188, Int.toNat_natCast]
  rw [hcanon, sigma_eq _ (by
    have : squarePart (n + 1) ≠ 0 := squarePart_ne_zero _
    omega)]
  rw [Int.cast_sum]
  simp only [Int.cast_natCast]

