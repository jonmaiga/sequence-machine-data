-- n = 2016
import Prog.A095.A0958
import Mathlib.Tactic

open SequenceMachineLib

private theorem roundAway_int {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α] (z : ℤ) :
    roundAway (z : α) = z := by
  have h1 : ⌊(1 / 2 : α)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [roundAway]
  split_ifs
  · rw [Int.floor_intCast_add, h1, add_zero]
  · rw [← Int.cast_neg, Int.floor_intCast_add, h1, add_zero, neg_neg]

private theorem roundAway_eq {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α] {x : α} (z : ℤ)
    (h : x = (z : α)) : roundAway x = z := by rw [h, roundAway_int]

private theorem a002024_a (n : ℕ) : ∀ r c : ℕ, 2 * n = r * (r + 1) + 2 * c → c ≤ r → A002024.P11700297927830783882.a n = r + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r c hn hc
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · have : r = 0 := by
        rcases Nat.eq_zero_or_pos r with h | h
        · exact h
        · nlinarith
      subst this
      simp [A002024.P11700297927830783882.a, rec_of_lt]
    · have hr : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; omega
        · exact h
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have st : A002024.P11700297927830783882.a n = (if n - A002024.P11700297927830783882.a (n - 1) < n
          then A002024.P11700297927830783882.a (n - A002024.P11700297927830783882.a (n - 1)) else 0) + 1 := by
        have w : ∀ m, m < n → (if m < n then rec [1] (fun n a => a (n - a (n - 1)) + 1) m else 0) = A002024.P11700297927830783882.a m :=
          fun m hm => by rw [ite_eq_left hm]; rfl
        conv_lhs => rw [A002024.P11700297927830783882.a, rec_of_le _ _ (by simp; omega)]
        simp only [w (n - 1) (by omega)]
        rfl
      have hq : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
      rcases Nat.eq_zero_or_pos c with rfl | hcp
      · have a1 := ih (n - 1) (by omega) s s (by omega) le_rfl
        rw [st, a1, ite_eq_left (by omega), ih (n - (s + 1)) (by omega) s 0 (by omega) (by omega)]
      · have a1 := ih (n - 1) (by omega) (s + 1) (c - 1) (by omega) (by omega)
        rw [st, a1, ite_eq_left (by omega), ih (n - (s + 1 + 1)) (by omega) s (c - 1) (by omega) (by omega)]

private theorem a002024_val (n r c : ℕ) (h : 2 * n = r * (r + 1) + 2 * c) (hc : c ≤ r) : A002024 (n + 1) = r + 1 := by
  simp only [A002024, Nat.add_sub_cancel, a002024_a n r c h hc]; push_cast; rfl

private theorem tri_row {n r : ℕ} (h1 : (2 * r + 1) ^ 2 ≤ 8 * n + 1) (h2 : 8 * n + 1 < (2 * r + 3) ^ 2) : triRow n = r := by
  have a : 2 * r + 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt'.mpr h1
  have b : Nat.sqrt (8 * n + 1) < 2 * r + 3 := Nat.sqrt_lt'.mpr h2
  rw [triRow]; omega

private theorem r2016 : triRow 2016 = 63 := tri_row (by norm_num) (by norm_num)

private theorem c2016 : triCol 2016 = 0 := by rw [triCol, r2016]

private theorem a004736_eq (n r c : ℕ) (h : 2 * n = r * (r + 1) + 2 * c) (hc : c ≤ r) :
    A004736 (n + 1) = (Nat.choose (r + 1 + 1) 2 : ℤ) - n := by
  simp only [A004736, A004736.P10337537277358081527.a, memo, Nat.add_sub_cancel, a002024_val n r c h hc, A000217, A000217.P10269402890581615239.a]
  rw [show ((r : ℤ) + 1).toNat = r + 1 by omega]

/-- The term at 2016 is T(64, 1) = 63^64. The program takes the base `% 63`, so it is below 63 and its power is smaller.
-/
theorem A095893.P17178902816803862312.incorrect : ¬ A095893.P17178902816803862312.Spec := by
  intro h
  have := h 2016
  have hk : A004736 (2016 + 1) = 64 := by
    rw [a004736_eq 2016 63 0 (by norm_num) (by norm_num)]; norm_num [Nat.choose_two_right]
  have hr : A095893 (2016 + 1) = 63 ^ 64 := by
    simp only [A095893, A095893.P14116179142159470635.a, memo, Nat.add_sub_cancel, c2016, r2016]
    rw [show (((63 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + 1) = ((64 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact roundAway_eq _ (by push_cast; norm_num)
  rw [A095893.P17178902816803862312.a, memo, hk, hr] at this
  have l : Int.tmod (A057554 (2016 + 2 + 2016)) 63 < 63 := Int.tmod_lt_of_pos _ (by norm_num)
  have l' : -63 < Int.tmod (A057554 (2016 + 2 + 2016)) 63 := Int.lt_tmod_of_pos _ (by norm_num)
  generalize Int.tmod (A057554 (2016 + 2 + 2016)) 63 = t at *
  rw [show (64 : ℤ) = ((64 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
  have t2 : t ^ 64 = 63 ^ 64 := by exact_mod_cast this
  have := (pow_left_inj₀ (abs_nonneg t) (by norm_num : (0 : ℤ) ≤ 63) (by norm_num : 64 ≠ 0)).mp (by
    rw [← t2]; exact Even.pow_abs (by decide) t)
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
