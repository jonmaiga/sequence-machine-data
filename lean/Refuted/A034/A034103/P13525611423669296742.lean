-- n = 241785163922968435069816
import Prog.A034.A0341
import Proof.A034.A034103
import Mathlib.Tactic

open SequenceMachineLib

/-- `A053644` is the highest power of two up to its argument, so it doubles from `n / 2` to `n`. -/
private theorem msb_step (n : ℕ) (hn : 2 ≤ n) : A053644 n = A053644 (n / 2) * 2 := by
  have half : ⌊(n : ℚ) / 2⌋.toNat = n / 2 := by
    rw [show (n : ℚ) / 2 = (n : ℚ) / ((2 : ℕ) : ℚ) by norm_num, Rat.floor_natCast_div_natCast]
    exact Int.toNat_natCast _
  simp only [A053644]
  conv_lhs => rw [A053644.P1707366427427647095.a, rec_of_le _ _ (by simpa using hn)]
  simp only [half]
  rw [ite_eq_left (by omega)]
  push_cast; rfl

private theorem msb_eq (k : ℕ) : ∀ r < 2 ^ k, A053644 (2 ^ k + r) = 2 ^ k := by
  induction k with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by simpa using hr
    simp [A053644, A053644.P1707366427427647095.a, rec_of_lt]; rfl
  | succ k ih =>
    intro r hr
    have pos : 0 < 2 ^ k := by positivity
    rw [pow_succ] at hr
    rw [msb_step _ (by rw [pow_succ]; omega), show (2 ^ (k + 1) + r) / 2 = 2 ^ k + r / 2 by rw [pow_succ]; omega,
      ih _ (by omega), pow_succ]

/-- `A153152 N` is `N + 1`, except at `N = 2^k - 1`, where the highest power of two changes. -/
private theorem incr_eq (N : ℕ) : A153152 N = (N : ℤ) + 1 - (A053644 (N + 1) - A053644 N) := by
  simp only [A153152, A153152.P1196970519686619201.a, A153152.P1196970519686619201.f1,
    A153152.P1196970519686619201.f2, memo_apply]
  rw [Finset.sum_range_succ (fun j => j) (N + 1)]
  push_cast
  ring

/-- When the square root of `N + 1` has the digit 7, the program gives `A153152 N` at the index of `N + 1`. -/
private theorem program_value (N : ℕ) (digit : ((7 : ℕ) : ℤ) = A023961 (N + 1)) :
    ∃ n, A034103.P13525611423669296742.a n = A153152 N := by
  classical
  refine ⟨Nat.count (fun j => ((7 : ℕ) : ℤ) = A023961 (j + 1)) N, ?_⟩
  change A153152 (Nat.nth (fun j => ((7 : ℕ) : ℤ) = A023961 (j + 1)) _) = _
  rw [Nat.nth_count (p := fun j => ((7 : ℕ) : ℤ) = A023961 (j + 1)) digit]

/-- `2^81` is the first power of two whose square root has 7 as its first digit after the point. The program finds
`2^81 - 1` and adds 1 with A153152, but `A153152 (2^81 - 1)` is `2^80`, so it gives `2^80` in place of `2^81`. The
square root of `2^80` is `2^40`, with 0 after the point, so by the anchor `2^80` is not a term. `n` is the number of
terms below `2^81`. -/
theorem A034103.P13525611423669296742.incorrect : ¬ A034103.P13525611423669296742.Spec := by
  intro h
  have digit : ((7 : ℕ) : ℤ) = A023961 (2 ^ 81 - 1 + 1) := by
    simp only [A023961, A023961.P880977855683765667.a, A010879, A010879.P10561743211919002802.a, A000196,
      A000196.P15434771586934192083.a, memo_apply, Nat.add_sub_cancel, Int.toNat_natCast]
    have : Nat.sqrt (100 * (2 ^ 81 - 1 + 1)) % 10 = 7 := by decide +kernel
    rw [this]
  -- the program at the index of `2^81`
  have program : ∃ n, A034103.P13525611423669296742.a n = 2 ^ 80 := by
    obtain ⟨n, hn⟩ := program_value (2 ^ 81 - 1) digit
    have above : A053644 (2 ^ 81 - 1 + 1) = 2 ^ 81 := msb_eq 81 0 (by norm_num)
    have below : A053644 (2 ^ 81 - 1) = 2 ^ 80 := msb_eq 80 (2 ^ 80 - 1) (by norm_num)
    refine ⟨n, ?_⟩
    rw [hn, incr_eq, above, below]
    norm_num
  obtain ⟨n, hn⟩ := program
  have term := h n
  rw [hn, A034103.anchor (n + 1) (by omega), Nat.add_sub_cancel] at term
  have value : Nat.nth (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) n = 2 ^ 80 := by
    exact_mod_cast term.symm
  -- a value of `Nat.nth` that is not 0 has the property
  have seven : ⌊10 * Real.sqrt ((2 ^ 80 : ℕ) : ℝ)⌋ % 10 = 7 := by
    rw [← value]
    by_cases fin : (Set.ofPred (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7)).Finite
    · rcases Nat.lt_or_ge n fin.toFinset.card with lt | ge
      · exact Nat.nth_mem_of_lt_card fin lt
      · rw [Nat.nth_of_card_le fin ge] at value
        norm_num at value
    · exact Nat.nth_mem_of_infinite fin n
  have root : Real.sqrt ((2 ^ 80 : ℕ) : ℝ) = 2 ^ 40 := by
    rw [show ((2 ^ 80 : ℕ) : ℝ) = (2 ^ 40) ^ 2 by norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [root, show (10 * 2 ^ 40 : ℝ) = ((10 * 2 ^ 40 : ℤ) : ℝ) by norm_num, Int.floor_intCast] at seven
  norm_num at seven
