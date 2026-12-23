import Prog.A033.A0332

open SequenceMachineLib

private lemma floor_nat_div_two (n : ℕ) : ⌊(n : ℚ) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · simp only [Int.cast_natCast]
    have h : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hq : (2 : ℚ) * (n / 2 : ℕ) ≤ (n : ℚ) := by exact_mod_cast h
    linarith
  · simp only [Int.cast_natCast]
    have h : n < 2 * (n / 2) + 2 := by omega
    have hq : (n : ℚ) < (2 : ℚ) * (n / 2 : ℕ) + 2 := by exact_mod_cast h
    linarith

private lemma a005187_zero : A005187.P3874015513960485494.a 0 = 0 := by
  unfold A005187.P3874015513960485494.a
  rw [SequenceMachineLib.rec_of_lt] <;> simp

private lemma a005187_step (n : ℕ) (hn : 0 < n) :
    A005187.P3874015513960485494.a n =
      A005187.P3874015513960485494.a (n / 2) + n := by
  unfold A005187.P3874015513960485494.a
  rw [SequenceMachineLib.rec_of_le]
  · simp only [floor_nat_div_two, Int.toNat_natCast]
    have hlt : n / 2 < n := Nat.div_lt_self hn (by omega)
    simp [hlt]
  · simp; omega

private lemma a000120_zero : A000120 0 = 0 := by
  simp [A000120, A000120.P2816527436160941581.a, A005187, a005187_zero,
    SequenceMachineLib.memo]

private lemma a000120_step (n : ℕ) (hn : 0 < n) :
    A000120 n = ((n % 2 : ℕ) : ℤ) + A000120 (n / 2) := by
  simp only [A000120, A000120.P2816527436160941581.a, A005187, SequenceMachineLib.memo]
  rw [a005187_step n hn]
  push_cast
  omega

private lemma a000120_xor_mod2 : ∀ s a b : ℕ, a + b ≤ s →
    A000120 (a ^^^ b) % 2 = (A000120 a + A000120 b) % 2 := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [a000120_zero]
  | succ s ih =>
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp [a000120_zero]
    by_cases hb : b = 0
    · subst hb
      simp [a000120_zero]
    have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hsum : a / 2 + b / 2 ≤ s := by omega
    have h_ih := ih (a / 2) (b / 2) hsum
    have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_div_two, Nat.testBit_div_two]
    have hmod : (a ^^^ b) % 2 = (a + b) % 2 := Nat.xor_mod_two_eq
    by_cases hx : a ^^^ b = 0
    · have h_eq : a = b := (Nat.xor_eq_zero_iff).mp hx
      subst h_eq
      rw [hx, a000120_zero]
      omega
    · have hx_pos : 0 < a ^^^ b := Nat.pos_of_ne_zero hx
      rw [a000120_step (a ^^^ b) hx_pos, a000120_step a ha_pos, a000120_step b hb_pos]
      rw [hdiv, hmod]
      omega

private lemma a005811_mod2 (n : ℕ) : A005811 n % 2 = ((n % 2 : ℕ) : ℤ) := by
  simp only [A005811, A005811.P8696411420205566785.a, SequenceMachineLib.memo]
  have h3188 : (A003188 n).toNat = n ^^^ (n / 2) := by
    simp only [A003188, A003188.P10544524695508875182.a, SequenceMachineLib.memo,
      floor_nat_div_two]
    have : Int.xor (n : ℤ) ((n / 2 : ℕ) : ℤ) = ((n ^^^ (n / 2) : ℕ) : ℤ) := by
      simp [Int.xor]
    rw [this, Int.toNat_natCast]
  rw [h3188]
  rw [a000120_xor_mod2 (n + n / 2) n (n / 2) le_rfl]
  by_cases hn : n = 0
  · subst hn; simp [a000120_zero]
  · rw [a000120_step n (Nat.pos_of_ne_zero hn)]
    omega

private lemma sub_ceil_half (k : ℤ) :
    k - ⌈(k : ℚ) / 2⌉ = ⌈(k : ℚ) / 2⌉ - k % 2 := by
  have hceil : 2 * ⌈(k : ℚ) / 2⌉ = k + k % 2 := by
    have hlo : (k : ℚ) / 2 ≤ ⌈(k : ℚ) / 2⌉ := Int.le_ceil _
    have hhi : (⌈(k : ℚ) / 2⌉ : ℚ) < (k : ℚ) / 2 + 1 := Int.ceil_lt_add_one _
    have hlo' : k ≤ 2 * ⌈(k : ℚ) / 2⌉ := by
      have : (k : ℚ) ≤ 2 * (⌈(k : ℚ) / 2⌉ : ℚ) := by linarith
      exact_mod_cast this
    have hhi' : 2 * ⌈(k : ℚ) / 2⌉ < k + 2 := by
      have : 2 * (⌈(k : ℚ) / 2⌉ : ℚ) < (k : ℚ) + 2 := by linarith
      exact_mod_cast this
    omega
  omega

theorem A033264.P9469113880985750427.correct : A033264.P9469113880985750427.Spec := by
  intro n
  simp only [A033264.P9469113880985750427.a, A033264, A033264.P160500174191644510.a,
    A069010, A069010.P14932719103722593844.a, SequenceMachineLib.memo]
  rw [sub_ceil_half (A005811 n), a005811_mod2 n]
