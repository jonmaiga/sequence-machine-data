import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(3, n)]-xor(n, -1)` -/
theorem A047391.P6509231261190992424.correct : A047391.P6509231261190992424.Spec := by
  classical
  have hf1 : ∀ j, P6509231261190992424.f1 j = Nat.lor 3 j := by
    intro j
    simp [P6509231261190992424.f1]
  have ht0 : Nat.testBit 3 0 = true := by decide
  have ht1 : Nat.testBit 3 1 = true := by decide
  have htest3 : ∀ i : ℕ, 2 ≤ i → Nat.testBit 3 i = false := by
    intro i hi
    have h3 : (3 : ℕ) = (1 : ℕ) ||| (2 : ℕ) := by decide
    rw [h3, Nat.testBit_lor]
    have h1 : Nat.testBit 1 i = false := by
      have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i) (by omega)
      simpa using hh
    have h2 : Nat.testBit 2 i = false := by
      have hh := Nat.testBit_two_pow_of_ne (n := 1) (m := i) (by omega)
      simpa using hh
    simp [h1, h2]
  have hlor_self : ∀ x : ℕ, x % 4 = 3 → Nat.lor 3 x = x := by
    intro x hx
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (3 ||| x) i = Nat.testBit x i
    rw [Nat.testBit_lor]
    have hb0 : Nat.testBit x 0 = true := by
      have h := Nat.testBit_mod_two_pow x 2 0
      have hx2 : x % 2 ^ 2 = 3 := by omega
      rw [hx2] at h
      have e : Nat.testBit 3 0 = true := by decide
      rw [e] at h
      simpa using h.symm
    have hb1 : Nat.testBit x 1 = true := by
      have h := Nat.testBit_mod_two_pow x 2 1
      have hx2 : x % 2 ^ 2 = 3 := by omega
      rw [hx2] at h
      have e : Nat.testBit 3 1 = true := by decide
      rw [e] at h
      simpa using h.symm
    by_cases hi0 : i = 0
    · subst hi0
      simp [ht0, hb0]
    · by_cases hi1 : i = 1
      · subst hi1
        simp [ht1, hb1]
      · have hi2 : 2 ≤ i := by omega
        have h3i : Nat.testBit 3 i = false := htest3 i hi2
        simp [h3i]
  have hp : ∀ x : ℕ, (∀ j, P6509231261190992424.f1 j ≠ x) ↔
      x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 := by
    intro x
    constructor
    · intro h
      have hxne : x % 4 ≠ 3 := by
        intro hx
        apply h x
        rw [hf1 x, hlor_self x hx]
      have hlt : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    · intro hxmod j hj
      rw [hf1 j] at hj
      have hb0 : Nat.testBit x 0 = true := by
        rw [← hj]
        show Nat.testBit (3 ||| j) 0 = true
        rw [Nat.testBit_lor]
        simp [ht0]
      have hb1 : Nat.testBit x 1 = true := by
        rw [← hj]
        show Nat.testBit (3 ||| j) 1 = true
        rw [Nat.testBit_lor]
        simp [ht1]
      have hmod0 : Nat.testBit x 0 = Nat.testBit (x % 4) 0 := by
        have h := Nat.testBit_mod_two_pow x 2 0
        simpa using h.symm
      have hmod1 : Nat.testBit x 1 = Nat.testBit (x % 4) 1 := by
        have h := Nat.testBit_mod_two_pow x 2 1
        simpa using h.symm
      rcases hxmod with hx | hx | hx
      · have e : Nat.testBit (0 : ℕ) 0 = false := by decide
        rw [hx, e, hb0] at hmod0
        simp at hmod0
      · have e : Nat.testBit (1 : ℕ) 1 = false := by decide
        rw [hx, e, hb1] at hmod1
        simp at hmod1
      · have e : Nat.testBit (2 : ℕ) 0 = false := by decide
        rw [hx, e, hb0] at hmod0
        simp at hmod0
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P6509231261190992424.f1 j ≠ x) m =
      3 * (m / 4) + min (m % 4) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P6509231261190992424.f1 j ≠ m
      · rw [if_pos hm]
        have hm4 := (hp m).mp hm
        have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 3 := by
          have hnot : ¬ (m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2) := by
            intro hh
            exact hm ((hp m).mpr hh)
          have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
          omega
        have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
  have hinf : {x : ℕ | ∀ j, P6509231261190992424.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    refine Or.inl ?_
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P6509231261190992424.f1 j ≠ x) n =
      4 * (n / 3) + n % 3 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hmemod := (hp _).mp hmem
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P6509231261190992424.f1 j ≠ x) n)] at hc
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P6509231261190992424.f1 j ≠ x) n) 4
    have h3 := Nat.div_add_mod n 3
    have hlt1 : Nat.nth (fun x => ∀ j, P6509231261190992424.f1 j ≠ x) n % 4 < 4 :=
      Nat.mod_lt _ (by norm_num)
    have hlt2 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  have hxor : ∀ n : ℕ, Int.xor (n : ℤ) (-1) = -(n : ℤ) - 1 := by
    intro n
    show Int.xor (Int.ofNat n) (Int.negSucc 0) = -(Int.ofNat n) - 1
    simp [Int.xor] <;> omega
  intro n
  have hfloor : ⌊((4 * (n + 1) : ℤ) - 1 : ℚ) / 3⌋ =
      (n : ℤ) + 1 + ((n / 3 : ℕ) : ℤ) := by
    have hnQ : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
      have h2 : ((3 * (n / 3) + n % 3 : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.div_add_mod n 3
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2
      exact h2.symm
    have heq : ((4 * (n + 1) : ℤ) - 1 : ℚ) / 3 =
        ((n : ℚ) + 1 + ((n / 3 : ℕ) : ℚ)) + ((n % 3 : ℕ) : ℚ) / 3 := by
      push_cast
      push_cast at hnQ
      linarith [hnQ]
    rw [heq, Int.floor_eq_iff]
    have hrlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hrQ : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hrlt
    have hr0 : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    constructor <;> linarith
  have ha : P6509231261190992424.a n =
      ((4 * (n / 3) + n % 3 : ℕ) : ℤ) - Int.xor (n : ℤ) (-1) := by
    simp only [P6509231261190992424.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hA : A047391 (n + 1) =
      (n : ℤ) + ⌊((4 * (n + 1) : ℤ) - 1 : ℚ) / 3⌋ := by
    simp only [A047391, A047391.P4342711291905320168.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
  rw [ha, hxor n, hA, hfloor]
  push_cast
  omega
