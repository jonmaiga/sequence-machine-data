import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[gcd(3, n)+2*n]` -/
theorem A047237.P10139505600450098873.correct : A047237.P10139505600450098873.Spec := by
  classical
  have hf : ∀ j : ℕ, P10139505600450098873.f1 j = Nat.gcd 3 j + 2 * j := by
    intro j
    simp only [P10139505600450098873.f1, SequenceMachineLib.memo_apply]
  have hgcd_cases : ∀ j : ℕ, Nat.gcd 3 j = if j % 3 = 0 then 3 else 1 := by
    intro j
    rw [Nat.gcd_rec]
    have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
      have hlt := Nat.mod_lt j (show 0 < 3 by norm_num)
      omega
    rcases hmod with h | h | h <;> rw [h] <;> decide
  have hiff : ∀ x : ℕ, (∀ j, P10139505600450098873.f1 j ≠ x) ↔
      x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 4 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push_neg at hcon
      have hlt : x % 6 < 6 := Nat.mod_lt x (by norm_num)
      have hcases : x % 6 = 3 ∨ x % 6 = 5 := by omega
      rcases hcases with hx6 | hx6
      · apply hx (3 * (x / 6) + 1)
        rw [hf]
        have hg : Nat.gcd 3 (3 * (x / 6) + 1) = 1 := by
          rw [hgcd_cases, if_neg (by omega)]
        rw [hg]
        have hxeq : x = 6 * (x / 6) + 3 := by omega
        omega
      · apply hx (3 * (x / 6) + 2)
        rw [hf]
        have hg : Nat.gcd 3 (3 * (x / 6) + 2) = 1 := by
          rw [hgcd_cases, if_neg (by omega)]
        rw [hg]
        have hxeq : x = 6 * (x / 6) + 5 := by omega
        omega
    · intro hx j hj
      rw [hf j, hgcd_cases j] at hj
      split_ifs at hj <;> rcases hx with hx | hx | hx | hx <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P10139505600450098873.f1 j ≠ x) m =
        m - 2 * (m / 6) - (if 4 ≤ m % 6 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : m % 6 < 6 := Nat.mod_lt m (by norm_num)
      rw [Nat.count_succ, ih]
      by_cases hp : ∀ j, P10139505600450098873.f1 j ≠ m
      · rw [if_pos hp]
        have hres := (hiff m).mp hp
        split_ifs <;> omega
      · rw [if_neg hp]
        have hres : ¬ (m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 4) :=
          fun h => hp ((hiff m).mpr h)
        have hcases : m % 6 = 3 ∨ m % 6 = 5 := by omega
        split_ifs <;> omega
  have hpE : ∀ n : ℕ, ∀ j, P10139505600450098873.f1 j ≠
      n + 2 * (n / 4) + (if n % 4 = 3 then 1 else 0) := by
    intro n
    apply (hiff _).mpr
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hcases with hn | hn | hn | hn
    · left
      rw [if_neg (by omega)]
      omega
    · right
      left
      rw [if_neg (by omega)]
      omega
    · right
      right
      left
      rw [if_neg (by omega)]
      omega
    · right
      right
      right
      rw [if_pos hn]
      omega
  have hcountE : ∀ n : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P10139505600450098873.f1 j ≠ x)
        (n + 2 * (n / 4) + (if n % 4 = 3 then 1 else 0)) = n := by
    intro n
    rw [hcount]
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hcases with hn | hn | hn | hn
    · rw [if_neg (by omega)]
      split_ifs <;> omega
    · rw [if_neg (by omega)]
      split_ifs <;> omega
    · rw [if_neg (by omega)]
      split_ifs <;> omega
    · rw [if_pos hn]
      split_ifs <;> omega
  have hnth : ∀ n : ℕ,
      Nat.nth (fun x : ℕ => ∀ j, P10139505600450098873.f1 j ≠ x) n =
        n + 2 * (n / 4) + (if n % 4 = 3 then 1 else 0) := by
    intro n
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P10139505600450098873.f1 j ≠ x) (hpE n)
    rw [hcountE n] at h
    exact h
  have hb : ∀ n : ℕ, P11499323888522605392.a n =
      n + 2 * (n / 4) + (if n % 4 = 3 then 1 else 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · have h0 : P11499323888522605392.a 0 = 0 := by
            have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
              (fun n a => a (n - 4) + 6)
              (show (0 : ℕ) < [0, 1, 2, 4].length by decide)
            simpa [P11499323888522605392.a] using h
          rw [h0]
          norm_num
        · have h1 : P11499323888522605392.a 1 = 1 := by
            have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
              (fun n a => a (n - 4) + 6)
              (show (1 : ℕ) < [0, 1, 2, 4].length by decide)
            simpa [P11499323888522605392.a] using h
          rw [h1]
          norm_num
        · have h2 : P11499323888522605392.a 2 = 2 := by
            have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
              (fun n a => a (n - 4) + 6)
              (show (2 : ℕ) < [0, 1, 2, 4].length by decide)
            simpa [P11499323888522605392.a] using h
          rw [h2]
          norm_num
        · have h3 : P11499323888522605392.a 3 = 4 := by
            have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
              (fun n a => a (n - 4) + 6)
              (show (3 : ℕ) < [0, 1, 2, 4].length by decide)
            simpa [P11499323888522605392.a] using h
          rw [h3]
          norm_num
      · have hn4 : 4 ≤ n := by omega
        have hrec := SequenceMachineLib.rec_of_le [0, 1, 2, 4]
          (fun n a => a (n - 4) + 6)
          (show [0, 1, 2, 4].length ≤ n by simpa using hn4)
        have hstep : P11499323888522605392.a n =
            P11499323888522605392.a (n - 4) + 6 := by
          dsimp only at hrec
          rw [if_pos (by omega : n - 4 < n)] at hrec
          exact hrec
        rw [hstep, ih (n - 4) (by omega)]
        split_ifs <;> omega
  intro n
  have ha : P10139505600450098873.a n =
      n + 2 * (n / 4) + (if n % 4 = 3 then 1 else 0) := by
    simp only [P10139505600450098873.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth n
  have hA : A047237 (n + 1) = (P11499323888522605392.a n : ℤ) := by
    simp [A047237]
  rw [hA, ha, hb n]
