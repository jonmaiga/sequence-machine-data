import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(2, -n)!]-1` -/
theorem A047262.P4951087901098124831.correct : A047262.P4951087901098124831.Spec := by
  have h2false : ∀ i : ℕ, i ≠ 1 → Int.testBit (2 : ℤ) i = false := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      decide
    · have hi2 : 2 ≤ i := by omega
      have hlt : (2 : ℕ) < 2 ^ i := by
        have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ i :=
          pow_le_pow_right₀ (by norm_num) hi2
        norm_num at hpow
        omega
      have hdiv : 2 / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
      show Nat.testBit 2 i = false
      simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hdiv]
  have h21 : Int.testBit (2 : ℤ) 1 = true := by decide
  have htest0 : ∀ i : ℕ, Int.testBit (0 : ℤ) i = false := by
    intro i
    show Nat.testBit 0 i = false
    simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow]
  have hint_ext : ∀ {a b : ℤ},
      (∀ i, Int.testBit a i = Int.testBit b i) → a = b := by
    intro a b h
    have hlt_pow : ∀ n : ℕ, n < 2 ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hpos : 0 < (2 : ℕ) ^ n := by positivity
        have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by
          rw [pow_succ]
          ring
        omega
    have htest_false : ∀ n i : ℕ, n < 2 ^ i → Nat.testBit n i = false := by
      intro n i hi
      simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hi]
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b =>
        have hab : a = b := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := h i
          simpa [Int.testBit] using hi
        rw [hab]
      | negSucc b =>
        exfalso
        have hi := h (a + b + 1)
        have h1 : a < 2 ^ (a + b + 1) := by
          have hle : (2 : ℕ) ^ a ≤ 2 ^ (a + b + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hlt := hlt_pow a
          omega
        have h2 : b < 2 ^ (a + b + 1) := by
          have hle : (2 : ℕ) ^ b ≤ 2 ^ (a + b + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hlt := hlt_pow b
          omega
        have ht1 := htest_false a (a + b + 1) h1
        have ht2 := htest_false b (a + b + 1) h2
        simp [Int.testBit, ht1, ht2] at hi
    | negSucc a =>
      cases b with
      | ofNat b =>
        exfalso
        have hi := h (a + b + 1)
        have h1 : a < 2 ^ (a + b + 1) := by
          have hle : (2 : ℕ) ^ a ≤ 2 ^ (a + b + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hlt := hlt_pow a
          omega
        have h2 : b < 2 ^ (a + b + 1) := by
          have hle : (2 : ℕ) ^ b ≤ 2 ^ (a + b + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hlt := hlt_pow b
          omega
        have ht1 := htest_false a (a + b + 1) h1
        have ht2 := htest_false b (a + b + 1) h2
        simp [Int.testBit, ht1, ht2] at hi
      | negSucc b =>
        have hab : a = b := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := h i
          simpa [Int.testBit] using hi
        rw [hab]
  have hland_true : ∀ x : ℤ, Int.testBit x 1 = true → Int.land 2 x = 2 := by
    intro x hx
    apply hint_ext
    intro i
    simp only [Int.testBit_land]
    by_cases hi : i = 1
    · subst hi
      simp [hx, h21]
    · simp [h2false i hi]
  have hland_false : ∀ x : ℤ, Int.testBit x 1 = false → Int.land 2 x = 0 := by
    intro x hx
    apply hint_ext
    intro i
    simp only [Int.testBit_land]
    by_cases hi : i = 1
    · subst hi
      simp [hx, h21, htest0]
    · simp [h2false i hi, htest0]
  have hf0 : A047262.P4951087901098124831.f1 0 = 1 := by
    have hb : Int.testBit (-((0 : ℕ) : ℤ)) 1 = false := by decide
    have hland := hland_false _ hb
    show Nat.factorial (Int.land 2 (-((0 : ℕ) : ℤ))).toNat = 1
    rw [hland]
    decide
  have hf1 : A047262.P4951087901098124831.f1 1 = 2 := by
    have hb : Int.testBit (-((1 : ℕ) : ℤ)) 1 = true := by decide
    have hland := hland_true _ hb
    show Nat.factorial (Int.land 2 (-((1 : ℕ) : ℤ))).toNat = 2
    rw [hland]
    decide
  have hf2 : A047262.P4951087901098124831.f1 2 = 2 := by
    have hb : Int.testBit (-((2 : ℕ) : ℤ)) 1 = true := by decide
    have hland := hland_true _ hb
    show Nat.factorial (Int.land 2 (-((2 : ℕ) : ℤ))).toNat = 2
    rw [hland]
    decide
  have hf3 : A047262.P4951087901098124831.f1 3 = 1 := by
    have hb : Int.testBit (-((3 : ℕ) : ℤ)) 1 = false := by decide
    have hland := hland_false _ hb
    show Nat.factorial (Int.land 2 (-((3 : ℕ) : ℤ))).toNat = 1
    rw [hland]
    decide
  have hf4 : A047262.P4951087901098124831.f1 4 = 1 := by
    have hb : Int.testBit (-((4 : ℕ) : ℤ)) 1 = false := by decide
    have hland := hland_false _ hb
    show Nat.factorial (Int.land 2 (-((4 : ℕ) : ℤ))).toNat = 1
    rw [hland]
    decide
  have ha : ∀ n : ℕ, A047262.P4951087901098124831.a n =
      ((∑ j ∈ Finset.range (n + 1), A047262.P4951087901098124831.f1 j : ℕ) : ℤ) - 1 := by
    intro n
    simp only [A047262.P4951087901098124831.a, SequenceMachineLib.memo_apply]
  have hAconv : ∀ k : ℕ, A047262 (k + 1) =
      (A047262.P17301446676815896594.a k : ℤ) := by
    intro k
    simp [A047262]
  have hfper : ∀ m : ℕ, A047262.P4951087901098124831.f1 (m + 4) =
      A047262.P4951087901098124831.f1 m := by
    intro m
    by_cases hm : m = 0
    · subst hm
      show A047262.P4951087901098124831.f1 4 = A047262.P4951087901098124831.f1 0
      rw [hf4, hf0]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      have hmod : (t + 4) / 2 % 2 = t / 2 % 2 := by omega
      have hbitN : Nat.testBit (t + 4) 1 = Nat.testBit t 1 := by
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hmod]
      have hbit : Int.testBit (-((t + 1 + 4 : ℕ) : ℤ)) 1 =
          Int.testBit (-((t + 1 : ℕ) : ℤ)) 1 := by
        show Bool.not (Nat.testBit (t + 4) 1) = Bool.not (Nat.testBit t 1)
        rw [hbitN]
      show Nat.factorial (Int.land 2 (-((t + 1 + 4 : ℕ) : ℤ))).toNat =
        Nat.factorial (Int.land 2 (-((t + 1 : ℕ) : ℤ))).toNat
      by_cases hb : Int.testBit (-((t + 1 : ℕ) : ℤ)) 1 = true
      · have hb2 : Int.testBit (-((t + 1 + 4 : ℕ) : ℤ)) 1 = true := by
          rw [hbit]
          exact hb
        rw [hland_true _ hb2, hland_true _ hb]
      · have hb_false : Int.testBit (-((t + 1 : ℕ) : ℤ)) 1 = false := by
          first
            | simpa using hb
            | exact Bool.eq_false_iff.mpr hb
            | cases hb2 : Int.testBit (-((t + 1 : ℕ) : ℤ)) 1 <;> simp_all
        have hb2 : Int.testBit (-((t + 1 + 4 : ℕ) : ℤ)) 1 = false := by
          rw [hbit]
          exact hb_false
        rw [hland_false _ hb2, hland_false _ hb_false]
  have hsum4 : ∀ m : ℕ, A047262.P4951087901098124831.f1 (m + 1) +
        A047262.P4951087901098124831.f1 (m + 2) +
        A047262.P4951087901098124831.f1 (m + 3) +
        A047262.P4951087901098124831.f1 (m + 4) = 6 := by
    intro m
    induction m with
    | zero =>
      show A047262.P4951087901098124831.f1 1 + A047262.P4951087901098124831.f1 2 +
        A047262.P4951087901098124831.f1 3 + A047262.P4951087901098124831.f1 4 = 6
      rw [hf1, hf2, hf3, hf4]
    | succ m IH =>
      show A047262.P4951087901098124831.f1 (m + 2) +
        A047262.P4951087901098124831.f1 (m + 3) +
        A047262.P4951087901098124831.f1 (m + 4) +
        A047262.P4951087901098124831.f1 (m + 5) = 6
      have hper : A047262.P4951087901098124831.f1 (m + 5) =
          A047262.P4951087901098124831.f1 (m + 1) := hfper (m + 1)
      rw [hper]
      omega
  have hBrec : ∀ m : ℕ, A047262.P17301446676815896594.a (m + 4) =
      A047262.P17301446676815896594.a m + 6 := by
    intro m
    have hlen : ([0, 2, 4, 5] : List ℕ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) hlen
    have e : m + 4 - 4 = m := by omega
    have lt : m < m + 4 := by omega
    simp only [A047262.P17301446676815896594.a]
    rw [h]
    simp [e, lt]
  have hBrecZ : ∀ m : ℕ,
      (A047262.P17301446676815896594.a (m + 4) : ℤ) =
        (A047262.P17301446676815896594.a m : ℤ) + 6 := by
    intro m
    have h := hBrec m
    exact_mod_cast h
  have hB0 : A047262.P17301446676815896594.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hB1 : A047262.P17301446676815896594.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hB2 : A047262.P17301446676815896594.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hB3 : A047262.P17301446676815896594.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hLrec : ∀ m : ℕ, A047262.P4951087901098124831.a (m + 4) =
      A047262.P4951087901098124831.a m + 6 := by
    intro m
    have hS5 : (∑ j ∈ Finset.range (m + 4 + 1), A047262.P4951087901098124831.f1 j) =
        (∑ j ∈ Finset.range (m + 4), A047262.P4951087901098124831.f1 j) +
          A047262.P4951087901098124831.f1 (m + 4) :=
      Finset.sum_range_succ _ _
    have hS4 : (∑ j ∈ Finset.range (m + 4), A047262.P4951087901098124831.f1 j) =
        (∑ j ∈ Finset.range (m + 3), A047262.P4951087901098124831.f1 j) +
          A047262.P4951087901098124831.f1 (m + 3) :=
      Finset.sum_range_succ _ _
    have hS3 : (∑ j ∈ Finset.range (m + 3), A047262.P4951087901098124831.f1 j) =
        (∑ j ∈ Finset.range (m + 2), A047262.P4951087901098124831.f1 j) +
          A047262.P4951087901098124831.f1 (m + 2) :=
      Finset.sum_range_succ _ _
    have hS2 : (∑ j ∈ Finset.range (m + 2), A047262.P4951087901098124831.f1 j) =
        (∑ j ∈ Finset.range (m + 1), A047262.P4951087901098124831.f1 j) +
          A047262.P4951087901098124831.f1 (m + 1) :=
      Finset.sum_range_succ _ _
    have hsumNat : (∑ j ∈ Finset.range (m + 4 + 1),
          A047262.P4951087901098124831.f1 j) =
        (∑ j ∈ Finset.range (m + 1), A047262.P4951087901098124831.f1 j) + 6 := by
      rw [hS5, hS4, hS3, hS2]
      have hs := hsum4 m
      omega
    have hc : ((∑ j ∈ Finset.range (m + 4 + 1),
          A047262.P4951087901098124831.f1 j : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range (m + 1), A047262.P4951087901098124831.f1 j : ℕ) : ℤ) + 6 := by
      exact_mod_cast hsumNat
    rw [ha (m + 4), ha m]
    linarith [hc]
  show ∀ n, A047262.P4951087901098124831.a n = A047262 (n + 1)
  intro n
  rw [hAconv n]
  induction n using Nat.strong_induction_on with
  | h n IH =>
    by_cases hn : n < 4
    · interval_cases n
      · rw [ha 0, hB0]
        norm_num [Finset.sum_range_succ, hf0]
      · rw [ha 1, hB1]
        norm_num [Finset.sum_range_succ, hf0, hf1]
      · rw [ha 2, hB2]
        norm_num [Finset.sum_range_succ, hf0, hf1, hf2]
      · rw [ha 3, hB3]
        norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [hLrec m, hBrecZ m, IH m (by omega)]
