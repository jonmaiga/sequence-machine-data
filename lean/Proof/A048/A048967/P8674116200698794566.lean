import Prog.A048.A0489

namespace A048967.P8674116200698794566

private def sierp : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.xor (2 * sierp n) (sierp n)

private lemma sierp_lt (n : ℕ) : sierp n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [sierp]
    have h1 : 2 * sierp n < 2 ^ (n + 2) := by
      have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      omega
    have h2 : sierp n < 2 ^ (n + 2) := by
      have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      omega
    exact Nat.xor_lt_two_pow h1 h2

private lemma sierp_testBit (n k : ℕ) :
    (sierp n).testBit k = decide (Nat.choose n k % 2 = 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      simp [sierp, Nat.choose_eq_zero_of_lt, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 1 < 2 ^ (k + 1) := by
        have := Nat.one_le_pow k 2 (by omega)
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      simp [Nat.div_eq_of_lt this]
  | succ n ih =>
    have hxor : (sierp (n + 1)).testBit k =
        Bool.xor ((2 * sierp n).testBit k) ((sierp n).testBit k) :=
      Nat.testBit_xor (2 * sierp n) (sierp n) k
    rw [hxor]
    cases k with
    | zero =>
      have h0 : (2 * sierp n).testBit 0 = false := by
        simp [Nat.testBit_zero]
      rw [h0, Bool.false_xor, ih 0]
      simp [Nat.choose_zero_right]
    | succ k =>
      have hshift : (2 * sierp n).testBit (k + 1) = (sierp n).testBit k := by
        have hdiv : 2 * sierp n / 2 = sierp n := by omega
        rw [Nat.testBit_succ, hdiv]
      rw [hshift, ih k, ih (k + 1), Nat.choose_succ_succ]
      cases h1 : Nat.choose n k % 2 with
      | zero =>
        cases h2 : Nat.choose n (k + 1) % 2 with
        | zero => simp [show (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 0 by omega]
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          simp [show (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 1 by omega]
      | succ m =>
        have hm : m = 0 := by omega
        subst hm
        cases h2 : Nat.choose n (k + 1) % 2 with
        | zero => simp [show (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 1 by omega]
        | succ m' =>
          have hm' : m' = 0 := by omega
          subst hm'
          simp [show (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 0 by omega]

private lemma a001317_eq (n : ℕ) : A001317 n = (sierp n : ℤ) := by
  induction n with
  | zero =>
    unfold A001317 A001317.P8261653114070389448.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp [sierp]
  | succ n ih =>
    unfold A001317 A001317.P8261653114070389448.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    dsimp only
    rw [Nat.add_sub_cancel, ite_eq_left (Nat.lt_succ_self n)]
    change A048724 (A001317 n).toNat = (sierp (n + 1) : ℤ)
    rw [ih]
    simp [A048724, A048724.P638821554898421701.a, sierp]

private def pop (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + pop (n / 2)
termination_by n
decreasing_by omega

private lemma pop_zero : pop 0 = 0 := by
  rw [pop]; simp

private lemma pop_eq (n : ℕ) : pop n = n % 2 + pop (n / 2) := by
  by_cases h : n = 0
  · subst h; simp [pop_zero]
  · conv_lhs => rw [pop]
    simp [h]

private lemma a005187_add_pop (n : ℕ) :
    A005187.P3874015513960485494.a n + pop n = 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      unfold A005187.P3874015513960485494.a
      rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
      simp [pop_zero]
    | succ k =>
      have hfloor : ⌊((k + 1 : ℕ) : ℚ) / 2⌋.toNat = (k + 1) / 2 := by
        have hfl : ⌊((k + 1 : ℕ) : ℚ) / 2⌋ = (((k + 1) / 2 : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff]
          constructor
          · have hq : (2 : ℚ) * (((k + 1) / 2 : ℕ) : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
              exact_mod_cast (by omega : 2 * ((k + 1) / 2) ≤ k + 1)
            rw [Int.cast_natCast]
            linarith
          · have hq : ((k + 1 : ℕ) : ℚ) < (2 : ℚ) * ((((k + 1) / 2 : ℕ) : ℚ) + 1) := by
              exact_mod_cast (by omega : k + 1 < 2 * ((k + 1) / 2 + 1))
            rw [Int.cast_natCast]
            linarith
        rw [hfl, Int.toNat_natCast]
      have ha : A005187.P3874015513960485494.a (k + 1) =
          A005187.P3874015513960485494.a ((k + 1) / 2) + (k + 1) := by
        unfold A005187.P3874015513960485494.a
        rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
        dsimp only
        rw [hfloor, ite_eq_left (by omega : (k + 1) / 2 < k + 1)]
      rw [ha, pop_eq (k + 1)]
      have hih := ih ((k + 1) / 2) (by omega)
      omega

private lemma a000120_eq_pop (n : ℕ) : A000120 n = (pop n : ℤ) := by
  simp only [A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply, A005187]
  have h := a005187_add_pop n
  omega

private lemma pop_eq_sum_testBit (m x : ℕ) (hx : x < 2 ^ m) :
    pop x = ∑ k ∈ Finset.range m, (if x.testBit k then 1 else 0) := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst this
    simp [pop_zero]
  | succ m ih =>
    rw [pop_eq x, Finset.sum_range_succ']
    have hdiv_lt : x / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    rw [ih (x / 2) hdiv_lt]
    have h0 : x % 2 = (if x.testBit 0 then 1 else 0) := by
      rw [Nat.testBit_zero]
      by_cases h : x % 2 = 1
      · simp [h]
      · simp [h]; omega
    rw [h0]
    have hsum :
        ∑ k ∈ Finset.range m, (if (x / 2).testBit k then 1 else 0) =
        ∑ k ∈ Finset.range m, (if x.testBit (k + 1) then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_succ]
    rw [hsum]
    omega

private lemma pop_compl_add (m x : ℕ) (hx : x < 2 ^ m) :
    pop (2 ^ m - 1 - x) + pop x = m := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst this
    simp [pop_zero]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hq_lt : x / 2 < 2 ^ m := by omega
    have hmod : (2 ^ (m + 1) - 1 - x) % 2 = 1 - x % 2 := by omega
    have hdiv : (2 ^ (m + 1) - 1 - x) / 2 = 2 ^ m - 1 - x / 2 := by omega
    rw [pop_eq (2 ^ (m + 1) - 1 - x), pop_eq x, hmod, hdiv]
    have hih := ih (x / 2) hq_lt
    omega

private lemma floor_two_mul_div_two (n : ℕ) :
    ⌊((2 * n : ℕ) : ℚ) / 2⌋.toNat = n := by
  have : ((2 * n : ℕ) : ℚ) / 2 = (n : ℚ) := by push_cast; ring
  rw [this, Int.floor_natCast]
  simp

private lemma pop_sierp_eq_a001316 (n : ℕ) :
    (pop (sierp n) : ℤ) = A001316 n := by
  rw [pop_eq_sum_testBit (n + 1) (sierp n) (sierp_lt n)]
  simp only [A001316, A001316.P6434973587264609955.a, A001316.P6434973587264609955.f1,
    SequenceMachineLib.memo_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sierp_testBit]
  by_cases h : Nat.choose n k % 2 = 1
  · simp [h]
  · simp [h]; omega

end A048967.P8674116200698794566

theorem A048967.P8674116200698794566.correct : A048967.P8674116200698794566.Spec := by
  intro n
  simp only [A048967.P8674116200698794566.a, SequenceMachineLib.memo_apply, A060632,
    A060632.P4006644986864804916.a, A048967.P8674116200698794566.floor_two_mul_div_two,
    A048967, A048967.P3595347913858362397.a,
    A219843, A219843.P18379057056590791838.a, A000225, A000225.P6535533121115206393.a,
    A048967.P8674116200698794566.a001317_eq, A048967.P8674116200698794566.a000120_eq_pop]
  have hs := A048967.P8674116200698794566.sierp_lt n
  have htoNat : (((2 ^ (n + 1) : ℤ) - 1) - (A048967.P8674116200698794566.sierp n : ℤ)).toNat =
      2 ^ (n + 1) - 1 - A048967.P8674116200698794566.sierp n := by
    have hpow : (2 ^ (n + 1) : ℤ) = ((2 ^ (n + 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [hpow]
    omega
  rw [htoNat]
  have hcompl := A048967.P8674116200698794566.pop_compl_add (n + 1)
    (A048967.P8674116200698794566.sierp n) hs
  have hpop := A048967.P8674116200698794566.pop_sierp_eq_a001316 n
  omega
