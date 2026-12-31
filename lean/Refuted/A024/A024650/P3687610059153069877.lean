-- n = 45
import Prog.A024.A0246
import Mathlib.Tactic

open SequenceMachineLib

/-- A nonzero value of `Nat.nth p` satisfies `p`. -/
private theorem nth_mem_of_ne_zero {p : ℕ → Prop} {n : ℕ} (h : Nat.nth p n ≠ 0) : p (Nat.nth p n) := by
  by_cases hf : (Set.ofPred p).Finite
  · rcases Nat.lt_or_ge n hf.toFinset.card with hn | hn
    · exact Nat.nth_mem_of_lt_card hf hn
    · exact absurd (Nat.nth_of_card_le hf hn) h
  · exact Nat.nth_mem_of_infinite hf n

private theorem dv10 (n : ℕ) : (⌊(n : ℚ) / 10⌋).toNat = n / 10 := by
  rw [show (n : ℚ) / 10 = (n : ℚ) / ((10 : ℕ) : ℚ) by norm_num, Rat.floor_natCast_div_natCast]
  exact Int.toNat_natCast _

private theorem a196563_step (n : ℕ) (hn : 10 ≤ n) :
    A196563.P12192156625480906411.a n = A196563.P12192156625480906411.a (n / 10) + A196563.P12192156625480906411.a (n % 10) := by
  conv_lhs => rw [A196563.P12192156625480906411.a, rec_of_le _ _ (by simp; omega)]
  dsimp only; rw [dv10]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl

private theorem a196564_step (n : ℕ) (hn : 10 ≤ n) :
    A196564.P8945567313368503187.a n = A196564.P8945567313368503187.a (n / 10) + A196564.P8945567313368503187.a (n % 10) := by
  conv_lhs => rw [A196564.P8945567313368503187.a, rec_of_le _ _ (by simp; omega)]
  dsimp only; rw [dv10]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl

private theorem len_small (n : ℕ) (hn : n < 10) : A055642 n = 1 := by
  simp only [A055642, A055642.P2478179801723442865.a, A196563, A196564, memo]
  interval_cases n <;> simp [A196563.P12192156625480906411.a, A196564.P8945567313368503187.a, rec_of_lt]

private theorem len_step (n : ℕ) (hn : 10 ≤ n) : A055642 n = A055642 (n / 10) + 1 := by
  have s := len_small (n % 10) (Nat.mod_lt _ (by norm_num))
  simp only [A055642, A055642.P2478179801723442865.a, A196563, A196564, memo] at s ⊢
  rw [a196563_step n hn, a196564_step n hn]
  push_cast
  linarith

private theorem a000392_step (n : ℕ) (hn : 2 ≤ n) :
    A000392.P9178358504257160679.a n = 3 * A000392.P9178358504257160679.a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 1 := by
  conv_lhs => rw [A000392.P9178358504257160679.a, rec_of_le _ _ (by simp; omega)]
  dsimp only
  rw [ite_eq_left (by omega)]; rfl

private theorem S3 : A000392 0 = 0 ∧ A000392 1 = 0 ∧ A000392 2 = 0 ∧ A000392 3 = 1 ∧ A000392 6 = 90 := by
  have a0 : A000392.P9178358504257160679.a 0 = 0 := by simp [A000392.P9178358504257160679.a, rec_of_lt]
  have a1 : A000392.P9178358504257160679.a 1 = 0 := by simp [A000392.P9178358504257160679.a, rec_of_lt]
  have a2 : A000392.P9178358504257160679.a 2 = 0 := by rw [a000392_step _ le_rfl]; norm_num [a1]
  have a3 : A000392.P9178358504257160679.a 3 = 1 := by rw [a000392_step _ (by norm_num)]; norm_num [a2]
  have a4 : A000392.P9178358504257160679.a 4 = 6 := by rw [a000392_step _ (by norm_num)]; norm_num [a3]
  have a5 : A000392.P9178358504257160679.a 5 = 25 := by rw [a000392_step _ (by norm_num)]; norm_num [a4]
  have a6 : A000392.P9178358504257160679.a 6 = 90 := by rw [a000392_step _ (by norm_num)]; norm_num [a5]
  simp only [A000392, a0, a1, a2, a3, a6, roundAway]; norm_num

private theorem mob1 : A008683 1 = 1 := by simp [A008683, A008683.P10736294816071761024.a, A008683.P10736294816071761024.f1]

private theorem mob6 : A008683 6 = 1 := by
  have p : Nat.primeFactors 6 = {2, 3} := by decide +kernel
  have f : ∀ q, Nat.factorization 6 q = Nat.factorization 2 q + Nat.factorization 3 q := by
    intro q
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num)]; rfl
  have f2 : Nat.factorization 6 2 = 1 := by
    rw [f, Nat.prime_two.factorization, Nat.prime_three.factorization]; simp
  have f3 : Nat.factorization 6 3 = 1 := by
    rw [f, Nat.prime_two.factorization, Nat.prime_three.factorization]; simp
  simp only [A008683, A008683.P10736294816071761024.a, A008683.P10736294816071761024.f1, memo]
  norm_num [p, f2, f3]

private theorem mobp (p : ℕ) (hp : p.Prime) : A008683 p = -1 := by
  simp only [A008683, A008683.P10736294816071761024.a, A008683.P10736294816071761024.f1, memo, Nat.sub_add_cancel hp.one_le]
  rw [hp.primeFactors]; simp [hp.factorization_self]

private theorem a056279_6 : A056279 6 = 89 := by
  have d : Nat.divisors 6 = {1, 2, 3, 6} := by decide +kernel
  simp only [A056279, A056279.P11880692133239066602.a, A056279.P11880692133239066602.f1, memo]
  norm_num [d, mob1, mob6, mobp 2 Nat.prime_two, mobp 3 Nat.prime_three, roundAway, S3]

private theorem len210 : A055642 210 = 3 := by
  rw [len_step _ (by norm_num), len_step _ (by norm_num), len_small _ (by norm_num)]; norm_num

private theorem a118759_210 : A118759 210 = 299 := by
  simp only [A118759, A118759.P5411898151704407720.a, A138902, A138902.P5579207600330249084.a, A000142, A000142.P3272619076580183195.a, memo, len210]
  norm_num [Nat.factorial, a056279_6]

private theorem a024650_step (n : ℕ) (hn : 0 < n) :
    A024650.P16440267356351200811.a n = 10 * A024650.P16440267356351200811.a (2 * (n / 9)) + n % 9 := by
  have e : (2 * ⌊(n : ℚ) / 9⌋).toNat = 2 * (n / 9) := by
    rw [show (n : ℚ) / 9 = (n : ℚ) / ((9 : ℕ) : ℚ) by norm_num, Rat.floor_natCast_div_natCast]
    omega
  conv_lhs => rw [A024650.P16440267356351200811.a, rec_of_le _ _ (by simp; omega)]
  simp only [e]
  rw [ite_eq_left (by omega)]; rfl

/-- 45 is 210 in base 9/2. The program lists the j with `A118759(j) % 20 < 9`, and A118759(210) = 299 in Lean, so 210 is
not in its list: at 45 it gives 111. -/
theorem A024650.P3687610059153069877.incorrect : ¬ A024650.P3687610059153069877.Spec := by
  intro h
  have := h 45
  have z : A024650.P16440267356351200811.a 0 = 0 := by simp [A024650.P16440267356351200811.a, rec_of_lt]
  have r : A024650 45 = 210 := by
    simp only [A024650]
    rw [a024650_step _ (by norm_num), show 2 * (45 / 9) = 10 by norm_num, a024650_step _ (by norm_num),
      show 2 * (10 / 9) = 2 by norm_num, a024650_step _ (by norm_num), show 2 * (2 / 9) = 0 by norm_num, z]
    norm_num
  rw [r] at this
  have t : A024650.P3687610059153069877.a 45 = 210 := by exact_mod_cast this
  simp only [A024650.P3687610059153069877.a, memo, nth_eq] at t
  have hp := nth_mem_of_ne_zero (n := 45)
    (p := fun j => A024650.P3687610059153069877.f1 j < (A024650.P3687610059153069877.f2 j : ℤ)) (by rw [t]; norm_num)
  rw [t] at hp
  simp only [A024650.P3687610059153069877.f1, A024650.P3687610059153069877.f2, memo, a118759_210] at hp
  revert hp; decide

/-- A prime near `2 ^ 197` of the form `⌊m * √5⌋`. -/
private def p : ℕ := 159 * 2 ^ 190 + 1

private def m : ℕ := 111586408146951796944998442526631828544803837836603279887589

/-- `⌊j * √5⌋`, as a natural number. -/
private noncomputable def f (j : ℕ) : ℕ := ⌊(j : ℝ) * Real.sqrt (5 : ℝ)⌋.toNat
