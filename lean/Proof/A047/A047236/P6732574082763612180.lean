import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(1, n)-n%3]` -/
theorem A047236.P6732574082763612180.correct : A047236.P6732574082763612180.Spec := by
  have hf1 : ∀ j, P6732574082763612180.f1 j =
        (Nat.xor 1 j : ℤ) - ((j % 3 : ℕ) : ℤ) := by
    intro j
    simp only [P6732574082763612180.f1, SequenceMachineLib.memo_apply]
  have hxormod : ∀ x : ℕ, Nat.xor 1 x % 2 = Nat.xor 1 (x % 2) := by
    intro x
    have h : (Nat.xor 1 x) % 2 ^ 1 = (1 % 2 ^ 1) ^^^ (x % 2 ^ 1) :=
      Nat.xor_mod_two_pow
    simpa using h
  have hxordiv : ∀ x : ℕ, Nat.xor 1 x / 2 = x / 2 := by
    intro x
    have h : (Nat.xor 1 x) / 2 ^ 1 = (1 / 2 ^ 1) ^^^ (x / 2 ^ 1) :=
      Nat.xor_div_two_pow
    simpa using h
  have hxoreq : ∀ x : ℕ, Nat.xor 1 x = 2 * (x / 2) + (1 - x % 2) := by
    intro x
    have hxr : Nat.xor 1 (x % 2) = 1 - x % 2 := by
      have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hcases with h | h <;> simp [h]
    have hdec := Nat.div_add_mod (Nat.xor 1 x) 2
    rw [hxordiv x, hxormod x, hxr] at hdec
    omega
  have hf_exp : ∀ j, P6732574082763612180.f1 j =
      (((2 * (j / 2) + (1 - j % 2)) : ℕ) : ℤ) - (((j % 3) : ℕ) : ℤ) := by
    intro j
    rw [hf1 j, hxoreq j]
  have hrec_iff : ∀ j, (∀ l < j, P6732574082763612180.f1 l <
        P6732574082763612180.f1 j) ↔
      (j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) := by
    intro j
    constructor
    · intro hrec
      by_contra hjnot
      have hcases : j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 5 := by omega
      rcases hcases with h | h | h
      · have hlt := hrec (j - 1) (by omega)
        rw [hf_exp (j - 1), hf_exp j] at hlt
        omega
      · have hlt := hrec (j - 2) (by omega)
        rw [hf_exp (j - 2), hf_exp j] at hlt
        omega
      · have hlt := hrec (j - 1) (by omega)
        rw [hf_exp (j - 1), hf_exp j] at hlt
        omega
    · intro hj l hl
      rw [hf_exp l, hf_exp j]
      omega
  have hcount_formula : ∀ m, Nat.count
        (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) m =
      3 * (m / 6) + (if 0 < m % 6 then 1 else 0) +
        (if 3 < m % 6 then 1 else 0) + (if 4 < m % 6 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
          m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hm with h | h | h | h | h | h <;> simp [h] <;>
        split_ifs <;> omega
  have hnth0 : ∀ q, Nat.nth
        (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) (3 * q) = 6 * q := by
    intro q
    have hp : (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) (6 * q) := by
      show (6 * q) % 6 = 0 ∨ (6 * q) % 6 = 3 ∨ (6 * q) % 6 = 4
      omega
    have hc : Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
        (6 * q) = 3 * q := by
      rw [hcount_formula]
      split_ifs <;> omega
    have h1 : Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
        (Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) (6 * q)) =
        6 * q := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hnth1 : ∀ q, Nat.nth
        (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) (3 * q + 1) =
        6 * q + 3 := by
    intro q
    have hp : (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) (6 * q + 3) := by
      show (6 * q + 3) % 6 = 0 ∨ (6 * q + 3) % 6 = 3 ∨ (6 * q + 3) % 6 = 4
      omega
    have hc : Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
        (6 * q + 3) = 3 * q + 1 := by
      rw [hcount_formula]
      split_ifs <;> omega
    have h1 : Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
        (Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
          (6 * q + 3)) = 6 * q + 3 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hnth2 : ∀ q, Nat.nth
        (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) (3 * q + 2) =
        6 * q + 4 := by
    intro q
    have hp : (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) (6 * q + 4) := by
      show (6 * q + 4) % 6 = 0 ∨ (6 * q + 4) % 6 = 3 ∨ (6 * q + 4) % 6 = 4
      omega
    have hc : Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
        (6 * q + 4) = 3 * q + 2 := by
      rw [hcount_formula]
      split_ifs <;> omega
    have h1 : Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
        (Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4)
          (6 * q + 4)) = 6 * q + 4 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hf6 : ∀ q, P6732574082763612180.f1 (6 * q) = 6 * (q : ℤ) + 1 := by
    intro q
    rw [hf_exp]
    omega
  have hf6_3 : ∀ q, P6732574082763612180.f1 (6 * q + 3) =
      6 * (q : ℤ) + 2 := by
    intro q
    rw [hf_exp]
    omega
  have hf6_4 : ∀ q, P6732574082763612180.f1 (6 * q + 4) =
      6 * (q : ℤ) + 4 := by
    intro q
    rw [hf_exp]
    omega
  have hfun : (fun j => ∀ l < j, P6732574082763612180.f1 l <
        P6732574082763612180.f1 j) =
      (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) := by
    funext j
    exact propext (hrec_iff j)
  have ha_eq : ∀ n, P6732574082763612180.a n = P6732574082763612180.f1
      (Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) n) := by
    intro n
    simp only [P6732574082763612180.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hfun]
  have hrecval : ∀ n, P6732574082763612180.a n =
      if n % 3 = 0 then 6 * (((n / 3) : ℕ) : ℤ) + 1
      else if n % 3 = 1 then 6 * (((n / 3) : ℕ) : ℤ) + 2
      else 6 * (((n / 3) : ℕ) : ℤ) + 4 := by
    intro n
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h
    · have hn : n = 3 * (n / 3) := by omega
      have hnthn : Nat.nth
          (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) n = 6 * (n / 3) := by
        conv_lhs => rw [hn]
        exact hnth0 (n / 3)
      rw [ha_eq n, hnthn, hf6 (n / 3), if_pos h]
    · have hn : n = 3 * (n / 3) + 1 := by omega
      have hnthn : Nat.nth
          (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) n =
          6 * (n / 3) + 3 := by
        conv_lhs => rw [hn]
        exact hnth1 (n / 3)
      have h0 : ¬ n % 3 = 0 := by omega
      rw [ha_eq n, hnthn, hf6_3 (n / 3), if_neg h0, if_pos h]
    · have hn : n = 3 * (n / 3) + 2 := by omega
      have hnthn : Nat.nth
          (fun j => j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4) n =
          6 * (n / 3) + 4 := by
        conv_lhs => rw [hn]
        exact hnth2 (n / 3)
      have h0 : ¬ n % 3 = 0 := by omega
      have h1' : ¬ n % 3 = 1 := by omega
      rw [ha_eq n, hnthn, hf6_4 (n / 3), if_neg h0, if_neg h1']
  have hR0 : A047236.P292911758985986532.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047236.P292911758985986532.a] using h
  have hR1 : A047236.P292911758985986532.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047236.P292911758985986532.a] using h
  have hR2 : A047236.P292911758985986532.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047236.P292911758985986532.a] using h
  have hR3 : A047236.P292911758985986532.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047236.P292911758985986532.a] using h
  have key : ∀ n, P6732574082763612180.a n =
      A047236.P292911758985986532.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hrecval, hR0, hR1, hR2, hR3]
      · have hn4' : 4 ≤ n := by omega
        have hRstep : A047236.P292911758985986532.a n =
            A047236.P292911758985986532.a (n - 1) +
            A047236.P292911758985986532.a (n - 3) -
            A047236.P292911758985986532.a (n - 4) := by
          have hle : ([1, 2, 4, 7] : List ℤ).length ≤ n := by
            show (4 : ℕ) ≤ n
            omega
          show SequenceMachineLib.rec [1, 2, 4, 7]
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n = _
          rw [SequenceMachineLib.rec_of_le [1, 2, 4, 7] _ hle]
          dsimp only
          rw [if_pos (show n - 1 < n by omega),
            if_pos (show n - 3 < n by omega),
            if_pos (show n - 4 < n by omega)] <;> rfl
        rw [hRstep, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega),
          ← ih (n - 4) (by omega), hrecval n, hrecval (n - 1),
          hrecval (n - 3), hrecval (n - 4)]
        have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hc with h | h | h
        · have h1 : (n - 1) % 3 = 2 := by omega
          have h3 : (n - 3) % 3 = 0 := by omega
          have h4 : (n - 4) % 3 = 2 := by omega
          simp [h, h1, h3, h4] <;> omega
        · have h1 : (n - 1) % 3 = 0 := by omega
          have h3 : (n - 3) % 3 = 1 := by omega
          have h4 : (n - 4) % 3 = 0 := by omega
          simp [h, h1, h3, h4] <;> omega
        · have h1 : (n - 1) % 3 = 1 := by omega
          have h3 : (n - 3) % 3 = 2 := by omega
          have h4 : (n - 4) % 3 = 1 := by omega
          simp [h, h1, h3, h4] <;> omega
  intro n
  rw [key n]
  simp [A047236]
