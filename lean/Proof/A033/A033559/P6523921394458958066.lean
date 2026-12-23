import Prog.A033.A0335
import SequenceMachineLib.Ogf
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Self-contained anchors for `A000040`, `A000720`, and `A151799` (adapted from `Proof.A000.*`,
`Proof.A151.A151799`, whose `.olean` files are not prebuilt in the verifier environment). -/

private lemma odd1_zero : A000040.P3917089138138407011.f1 0 = 2 := by
  simp [A000040.P3917089138138407011.f1, SequenceMachineLib.rec_of_lt]

private lemma odd1_succ (j : ℕ) : A000040.P3917089138138407011.f1 (j + 1) = 2 * j + 1 := by
  induction j with
  | zero => simp [A000040.P3917089138138407011.f1, SequenceMachineLib.rec_of_lt]
  | succ j ih =>
    have h : A000040.P3917089138138407011.f1 (j + 2) =
        A000040.P3917089138138407011.f1 (j + 1) + 2 := by
      simp only [A000040.P3917089138138407011.f1]
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp
    rw [h, ih]
    ring

private lemma odd1_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ j, A000040.P3917089138138407011.f1 j = p := by
  rcases hp.eq_two_or_odd with h | h
  · exact ⟨0, by rw [odd1_zero, h]⟩
  · exact ⟨(p - 1) / 2 + 1, by rw [odd1_succ]; omega⟩

private lemma odd1_S_infinite :
    (Set.ofPred fun j : ℕ => (A000040.P3917089138138407011.f1 j).Prime).Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (2 * N + 3)
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hj : (A000040.P3917089138138407011.f1 ((p - 1) / 2 + 1)).Prime := by
    rw [odd1_succ, show 2 * ((p - 1) / 2) + 1 = p by omega]
    exact hp
  have := hN hj
  omega

private lemma odd1_lt {i j : ℕ} (hij : i < j)
    (hj : (A000040.P3917089138138407011.f1 j).Prime) :
    A000040.P3917089138138407011.f1 i < A000040.P3917089138138407011.f1 j := by
  rcases j with _ | _ | j
  · omega
  · rw [odd1_succ 0] at hj
    exact absurd hj Nat.not_prime_one
  · rcases i with _ | i
    · rw [odd1_zero, odd1_succ]; omega
    · rw [odd1_succ, odd1_succ]; omega

private lemma A000040_anchor (n : ℕ) (_hn : 1 ≤ n) :
    A000040 n = (Nat.nth Nat.Prime (n - 1) : ℤ) := by
  let S : ℕ → Prop := fun j => (A000040.P3917089138138407011.f1 j).Prime
  have hnth : ∀ m, A000040.P3917089138138407011.f1 (Nat.nth S m) = Nat.nth Nat.Prime m := by
    intro m
    have hall : ∀ k : ℕ, k ∈ {k : ℕ | ∀ hf : (Set.ofPred Nat.Prime).Finite, k < hf.toFinset.card} :=
      fun k hf => absurd hf Nat.infinite_setOfPred_prime
    have hmono : StrictMono fun k => A000040.P3917089138138407011.f1 (Nat.nth S k) :=
      fun a b hab =>
        odd1_lt (Nat.nth_strictMono odd1_S_infinite hab)
          (Nat.nth_mem_of_infinite odd1_S_infinite b)
    refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := Nat.Prime)
      (fun k => A000040.P3917089138138407011.f1 (Nat.nth S k))
      ?_ ?_ (hmono.strictMonoOn _) (hall m)
    · intro p hp
      obtain ⟨j, hj⟩ := odd1_of_prime hp
      have hS : S j := by show (A000040.P3917089138138407011.f1 j).Prime; rw [hj]; exact hp
      exact ⟨Nat.count S j, hall _, by simp only [Nat.nth_count hS, hj]⟩
    · intro k _
      exact Nat.nth_mem_of_infinite odd1_S_infinite k
  simp only [A000040, A000040.P3917089138138407011.a, SequenceMachineLib.nth_eq,
    SequenceMachineLib.memo_apply]
  exact congrArg Nat.cast (hnth (n - 1))

private lemma A000720_term_eq (m : ℕ) :
    Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors m, Nat.factorization m p)) 2 =
      if m.Prime then 1 else 0 := by
  have hs : ∑ p ∈ Nat.primeFactors m, Nat.factorization m p = ArithmeticFunction.cardFactors m := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [hs]
  by_cases hp : m.Prime
  · simp [hp, ArithmeticFunction.cardFactors_apply_prime hp]
  · have h1 : ArithmeticFunction.cardFactors m ≠ 1 :=
      fun h => hp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
    simp only [hp, ↓reduceIte]
    generalize ArithmeticFunction.cardFactors m = k at h1 ⊢
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> simp_all
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 < k)]
      rfl

private lemma A000720_anchor (n : ℕ) (hn : 1 ≤ n) : A000720 n = (Nat.primeCounting n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [A000720, A000720.P1755771944745605250.a, A000720.P1755771944745605250.f1,
    A000720.P1755771944745605250.f2, SequenceMachineLib.memo_apply, Nat.add_sub_cancel,
    A000720_term_eq]
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Finset.card_filter,
    Finset.sum_range_succ' _ (m + 1)]
  simp [Nat.not_prime_zero]

private lemma A151799_anchor (n : ℕ) (hn : 3 ≤ n) :
    ∃ p : ℕ, A151799 n = p ∧ IsGreatest {q : ℕ | q.Prime ∧ q < n} p := by
  have hk : 1 ≤ Nat.count Nat.Prime n := by
    have := Nat.count_strict_mono Nat.prime_two (show 2 < n by omega)
    omega
  refine ⟨Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1), ?_, ⟨Nat.prime_nth_prime _,
    Nat.nth_lt_of_lt_count (by omega)⟩, ?_⟩
  · have hpc : Nat.primeCounting (n - 1) = Nat.count Nat.Prime n := by
      rw [Nat.primeCounting, Nat.primeCounting', show n - 1 + 1 = n by omega]
    simp only [A151799, A151799.P1836476777957611455.a, SequenceMachineLib.memo_apply,
      show n - 3 + 2 = n - 1 by omega, A000720_anchor (n - 1) (by omega), Int.toNat_natCast, hpc]
    exact A000040_anchor _ hk
  · rintro q ⟨hq, hqn⟩
    by_contra h
    have hc := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.count Nat.Prime n - 1)
    have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) + 1) =
        Nat.count Nat.Prime n := by
      rw [Nat.count_succ, hc]
      simp only [Nat.prime_nth_prime, ↓reduceIte]
      omega
    have h2 := Nat.count_monotone Nat.Prime
      (show Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) + 1 ≤ q by omega)
    have h3 := Nat.count_strict_mono hq hqn
    omega

private lemma ogf_A000463_even (j : ℕ) :
    SequenceMachineLib.ogf [1, 1, -1, 1] [1, 0, -3, 0, 3, 0, -1] (2 * j) = (j : ℤ) + 1 := by
  let f := SequenceMachineLib.ogf [1, 1, -1, 1] [1, 0, -3, 0, 3, 0, -1]
  have hf_rec : ∀ m, 6 ≤ m → f m = 3 * f (m - 2) - 3 * f (m - 4) + f (m - 6) := by
    intro m hm
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, -1, 1] [1, 0, -3, 0, 3, 0, -1] m
      (by simp; omega) (by simp; omega)
    change f m = -∑ i ∈ Finset.range 6,
      ([1, 0, -3, 0, 3, 0, -1] : List ℤ).getD (i + 1) 0 * f (m - (i + 1)) at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at h
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd] at h
    omega
  have h0 : f 0 = 1 := by
    change SequenceMachineLib.ogf _ _ 0 = 1
    rw [SequenceMachineLib.ogf_apply]; simp
  have h1 : f 1 = 1 := by
    change SequenceMachineLib.ogf _ _ 1 = 1
    rw [SequenceMachineLib.ogf_apply]; simp
  have h2 : f 2 = 2 := by
    change SequenceMachineLib.ogf _ _ 2 = 2
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
    change (-1 : ℤ) - (0 + (-3) * f 0 + 0 * f 1) = 2
    rw [h0, h1]; norm_num
  have h3 : f 3 = 4 := by
    change SequenceMachineLib.ogf _ _ 3 = 4
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
    change (1 : ℤ) - (0 + 0 * f 0 + (-3) * f 1 + 0 * f 2) = 4
    rw [h0, h1, h2]; norm_num
  have h4 : f 4 = 3 := by
    change SequenceMachineLib.ogf _ _ 4 = 3
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero,
      List.getD_nil]
    change (0 : ℤ) - (0 + 3 * f 0 + 0 * f 1 + (-3) * f 2 + 0 * f 3) = 3
    rw [h0, h1, h2, h3]; norm_num
  show f (2 * j) = (j : ℤ) + 1
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simpa using h0
    | 1 => simpa using h2
    | 2 => simpa using h4
    | k + 3 =>
      have hr := hf_rec (2 * (k + 3)) (by omega)
      rw [show 2 * (k + 3) - 2 = 2 * (k + 2) by omega,
          show 2 * (k + 3) - 4 = 2 * (k + 1) by omega,
          show 2 * (k + 3) - 6 = 2 * k by omega,
          ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)] at hr
      omega

private lemma A000463_odd (j : ℕ) : A000463 (2 * j + 1) = (j : ℤ) + 1 := by
  simp only [A000463, A000463.P12823843711767183501.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  exact ogf_A000463_even j

private lemma A001281_even (k : ℕ) : A001281 (2 * k) = (k : ℤ) := by
  simp only [A001281, A001281.P15107032606590422584.a, SequenceMachineLib.memo_apply]
  have hcos : Real.cos (Real.pi * ((2 * k : ℕ) : ℝ)) = 1 := by
    rw [show Real.pi * ((2 * k : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi k
  rw [hcos]
  have hval : (((7 * (2 * k : ℕ) : ℤ) - 2 : ℝ) - ((5 * (2 * k : ℕ) : ℤ) - 2 : ℝ) * 1) / 4 =
      (k : ℝ) := by
    push_cast; ring
  rw [hval]
  unfold SequenceMachineLib.roundAway
  rw [ite_eq_left (Nat.cast_nonneg k)]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma A007918_f1_eq (j : ℕ) :
    A007918.P9623913995348804173.f1 j = if 1 ≤ j ∧ (j - 1).Prime then 1 else 0 := by
  simp only [A007918.P9623913995348804173.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ i, A007918.P9623913995348804173.f2 i = (Nat.nth Nat.Prime i : ℤ) + 1 := by
    intro i
    simp only [A007918.P9623913995348804173.f2, A008864, A008864.P9177617808325052279.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [A000040_anchor (i + 1) (by omega), Nat.add_sub_cancel]
  have hiff : (∃ i, A007918.P9623913995348804173.f2 i = (j : ℤ)) ↔ 1 ≤ j ∧ (j - 1).Prime := by
    constructor
    · rintro ⟨i, hi⟩
      rw [hf2 i] at hi
      have hnat : Nat.nth Nat.Prime i + 1 = j := by omega
      exact ⟨by omega, by rw [show j - 1 = Nat.nth Nat.Prime i by omega]; exact Nat.prime_nth_prime i⟩
    · rintro ⟨hj, hp⟩
      refine ⟨Nat.count Nat.Prime (j - 1), ?_⟩
      rw [hf2, Nat.nth_count hp]
      omega
  by_cases h : 1 ≤ j ∧ (j - 1).Prime
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma A007918_sum_f1 (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), A007918.P9623913995348804173.f1 j =
      Nat.count Nat.Prime (m + 1) := by
  simp_rw [A007918_f1_eq]
  rw [Finset.sum_range_succ']
  simp only [show ¬(1 ≤ 0 ∧ Nat.Prime (0 - 1)) by omega, ↓reduceIte, add_zero, Nat.add_sub_cancel]
  have hsimp : ∀ j : ℕ, (if 1 ≤ j + 1 ∧ j.Prime then (1 : ℕ) else 0) = if j.Prime then 1 else 0 := by
    intro j; simp
  simp_rw [hsimp]
  rw [Finset.sum_boole, Nat.cast_id]
  rw [Nat.count_eq_card_filter_range]

private lemma A151800_eq_nth (m : ℕ) :
    A151800 m = (Nat.nth Nat.Prime (Nat.count Nat.Prime (m + 1)) : ℤ) := by
  simp only [A151800, A151800.P4570031678714564115.a, A007918, A007918.P9623913995348804173.a,
    SequenceMachineLib.memo_apply, A007918_sum_f1 m]
  rw [A000040_anchor _ (by omega), Nat.add_sub_cancel]

private lemma A013633_even_ge_two (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ A013633 (n + 4) = (2 * k : ℤ) := by
  have h136 : A013633 (n + 4) = A151800 (n + 4) - A151799 (n + 4) := by
    simp only [A013633, A013633.P4197287257682480100.a, SequenceMachineLib.memo_apply,
      show n + 4 - 3 + 3 = n + 4 by omega]
  rw [h136, A151800_eq_nth (n + 4)]
  obtain ⟨p, hp_eq, hp_mem, hp_max⟩ := A151799_anchor (n + 4) (by omega)
  rw [hp_eq]
  set q := Nat.nth Nat.Prime (Nat.count Nat.Prime (n + 5)) with hq_def
  have hq_prime : q.Prime := Nat.prime_nth_prime _
  have hq_ge : n + 5 ≤ q := by
    by_contra hlt
    push Not at hlt
    have hc1 := Nat.count_strict_mono hq_prime hlt
    have hc2 : Nat.count Nat.Prime q = Nat.count Nat.Prime (n + 5) :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.count Nat.Prime (n + 5))
    omega
  have hp_prime : p.Prime := hp_mem.1
  have hp_lt : p < n + 4 := hp_mem.2
  have hp_ge : 3 ≤ p := hp_max ⟨by decide, by omega⟩
  have hq_odd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  refine ⟨(q - p) / 2, by omega, by omega⟩

theorem A033559.P6523921394458958066.correct : A033559.P6523921394458958066.Spec := by
  intro n
  simp only [A033559.P6523921394458958066.a, A033559, A033559.P14899625176266701569.a,
    SequenceMachineLib.memo_apply, show n + 4 - 4 = n by omega]
  obtain ⟨k, hk, heq⟩ := A013633_even_ge_two n
  rw [heq]
  have h1 : ((2 * k : ℤ) - 1).toNat = 2 * (k - 1) + 1 := by omega
  have h2 : (2 * k : ℤ).toNat = 2 * k := by omega
  rw [h1, h2, A000463_odd (k - 1), A001281_even k]
  omega
