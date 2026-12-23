import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*(n-gcd(3, n))]` -/
theorem A047251.P9924251231232914512.correct : A047251.P9924251231232914512.Spec := by
  classical
  set G : ℕ → ℕ := fun n => 6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5) with hGdef
  have hG_apply : ∀ n, G n = 6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5) := by
    intro n
    simp [hGdef]
  have hf1 : ∀ j, P9924251231232914512.f1 j = if j % 3 = 0 then 2 * (j : ℤ) - 6 else 2 * (j : ℤ) - 2 := by
    intro j
    have hgcd : Nat.gcd 3 j = if j % 3 = 0 then 3 else 1 := by
      have hrec : Nat.gcd 3 j = Nat.gcd (j % 3) 3 := Nat.gcd_rec 3 j
      by_cases hj : j % 3 = 0
      · rw [if_pos hj, hrec, hj] <;> decide
      · have hj2 : j % 3 = 1 ∨ j % 3 = 2 := by omega
        rw [if_neg hj, hrec]
        rcases hj2 with h | h <;> rw [h] <;> decide
    simp only [P9924251231232914512.f1, SequenceMachineLib.memo_apply, hgcd]
    split_ifs <;> push_cast <;> ring
  have hp_iff : ∀ x : ℕ, (∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) ↔ x % 6 = 1 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      by_contra hnot
      push_neg at hnot
      have hxmod : x % 6 = 0 ∨ x % 6 = 2 := by omega
      rcases hxmod with hm | hm
      · apply hx (x / 2 + 1)
        rw [hf1, if_neg (show ¬ (x / 2 + 1) % 3 = 0 by omega)]
        have hnat : 2 * (x / 2 + 1) = x + 2 := by omega
        have hcast : (2 : ℤ) * ((x / 2 + 1 : ℕ) : ℤ) = (x : ℤ) + 2 := by exact_mod_cast hnat
        omega
      · apply hx (x / 2 + 1)
        rw [hf1, if_neg (show ¬ (x / 2 + 1) % 3 = 0 by omega)]
        have hnat : 2 * (x / 2 + 1) = x + 2 := by omega
        have hcast : (2 : ℤ) * ((x / 2 + 1 : ℕ) : ℤ) = (x : ℤ) + 2 := by exact_mod_cast hnat
        omega
    · intro hx j hj
      rw [hf1] at hj
      split_ifs at hj <;> rcases hx with h | h | h | h <;> omega
  have hpG : ∀ n, ∀ j, P9924251231232914512.f1 j ≠ ((G n : ℕ) : ℤ) := by
    intro n
    rw [hp_iff]
    simp only [hG_apply]
    split_ifs <;> omega
  have hcount_true : ∀ m : ℕ, (∀ j, P9924251231232914512.f1 j ≠ (m : ℤ)) → Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (m + 1) = Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) m + 1 := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcount_false : ∀ m : ℕ, ¬ (∀ j, P9924251231232914512.f1 j ≠ (m : ℤ)) → Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (m + 1) = Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) m := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcountG : ∀ n, Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (G n) = n := by
    intro n
    induction n with
    | zero =>
      have hG0 : G 0 = 1 := by simp [hG_apply]
      rw [hG0]
      have h0 : ¬ (∀ j, P9924251231232914512.f1 j ≠ ((0 : ℕ) : ℤ)) := by
        rw [hp_iff]
        norm_num
      have hh := hcount_false 0 h0
      simpa using hh
    | succ n ih =>
      have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h4 with h | h | h | h
      · have hsucc : G (n + 1) = G n + 2 := by simp only [hG_apply]; split_ifs <;> omega
        have hnot : ¬ (∀ j, P9924251231232914512.f1 j ≠ ((G n + 1 : ℕ) : ℤ)) := by
          rw [hp_iff]
          simp only [hG_apply]
          split_ifs <;> omega
        have step2 : Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (G n + 2) = Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (G n + 1) := by
          have e : G n + 2 = (G n + 1) + 1 := by omega
          rw [e]
          exact hcount_false (G n + 1) hnot
        rw [hsucc, step2, hcount_true (G n) (hpG n), ih]
      · have hsucc : G (n + 1) = G n + 1 := by simp only [hG_apply]; split_ifs <;> omega
        rw [hsucc, hcount_true (G n) (hpG n), ih]
      · have hsucc : G (n + 1) = G n + 1 := by simp only [hG_apply]; split_ifs <;> omega
        rw [hsucc, hcount_true (G n) (hpG n), ih]
      · have hsucc : G (n + 1) = G n + 2 := by simp only [hG_apply]; split_ifs <;> omega
        have hnot : ¬ (∀ j, P9924251231232914512.f1 j ≠ ((G n + 1 : ℕ) : ℤ)) := by
          rw [hp_iff]
          simp only [hG_apply]
          split_ifs <;> omega
        have step2 : Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (G n + 2) = Nat.count (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (G n + 1) := by
          have e : G n + 2 = (G n + 1) + 1 := by omega
          rw [e]
          exact hcount_false (G n + 1) hnot
        rw [hsucc, step2, hcount_true (G n) (hpG n), ih]
  have hnth : ∀ n, Nat.nth (fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) n = G n := by
    intro n
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P9924251231232914512.f1 j ≠ (x : ℤ)) (hpG n)
    rw [hcountG n] at h
    exact h
  have ha : ∀ n, P9924251231232914512.a n = G n := by
    intro n
    simp only [P9924251231232914512.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  have hB0 : P12400982931357912050.a 0 = 1 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (by decide)
  have hB1 : P12400982931357912050.a 1 = 3 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (by decide)
  have hB2 : P12400982931357912050.a 2 = 4 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (by decide)
  have hB3 : P12400982931357912050.a 3 = 5 := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (by decide)
  have hB : ∀ n, P12400982931357912050.a n = ((G n : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      by_cases hnlt : n < 4
      · interval_cases n
        · rw [hB0]; norm_num [hG_apply]
        · rw [hB1]; norm_num [hG_apply]
        · rw [hB2]; norm_num [hG_apply]
        · rw [hB3]; norm_num [hG_apply]
      · have hnge : 4 ≤ n := by omega
        have hrec : P12400982931357912050.a n = 2 * P12400982931357912050.a (n - 1) - 2 * P12400982931357912050.a (n - 2) + 2 * P12400982931357912050.a (n - 3) - P12400982931357912050.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (show ([1, 3, 4, 5] : List ℤ).length ≤ n by simpa using hnge)
          dsimp only at h
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 2 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)] at h
          exact h
        rw [hrec, IH (n - 1) (by omega), IH (n - 2) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
        have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases h4 with h | h | h | h
        · simp [hG_apply, h, show (n - 1) % 4 = 3 by omega, show (n - 2) % 4 = 2 by omega, show (n - 3) % 4 = 1 by omega, show (n - 4) % 4 = 0 by omega, show (n - 1) / 4 = n / 4 - 1 by omega, show (n - 2) / 4 = n / 4 - 1 by omega, show (n - 3) / 4 = n / 4 - 1 by omega, show (n - 4) / 4 = n / 4 - 1 by omega] <;> omega
        · simp [hG_apply, h, show (n - 1) % 4 = 0 by omega, show (n - 2) % 4 = 3 by omega, show (n - 3) % 4 = 2 by omega, show (n - 4) % 4 = 1 by omega, show (n - 1) / 4 = n / 4 by omega, show (n - 2) / 4 = n / 4 - 1 by omega, show (n - 3) / 4 = n / 4 - 1 by omega, show (n - 4) / 4 = n / 4 - 1 by omega] <;> omega
        · simp [hG_apply, h, show (n - 1) % 4 = 1 by omega, show (n - 2) % 4 = 0 by omega, show (n - 3) % 4 = 3 by omega, show (n - 4) % 4 = 2 by omega, show (n - 1) / 4 = n / 4 by omega, show (n - 2) / 4 = n / 4 by omega, show (n - 3) / 4 = n / 4 - 1 by omega, show (n - 4) / 4 = n / 4 - 1 by omega] <;> omega
        · simp [hG_apply, h, show (n - 1) % 4 = 2 by omega, show (n - 2) % 4 = 1 by omega, show (n - 3) % 4 = 0 by omega, show (n - 4) % 4 = 3 by omega, show (n - 1) / 4 = n / 4 by omega, show (n - 2) / 4 = n / 4 by omega, show (n - 3) / 4 = n / 4 by omega, show (n - 4) / 4 = n / 4 - 1 by omega] <;> omega
  intro n
  rw [ha n]
  have hA : A047251 (n + 1) = P12400982931357912050.a n := rfl
  rw [hA, hB n]
