import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(comp[or(2, n)]-n/4)` -/
theorem A047377.P14967302024397591046.correct : A047377.P14967302024397591046.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P14967302024397591046.f1 j = Nat.lor 2 j := by
    intro j
    simp only [P14967302024397591046.f1, SequenceMachineLib.memo_apply]
  have h1false : ∀ x : ℕ, x % 4 < 2 → Nat.testBit x 1 = false := by
    intro x hx
    show Nat.testBit x (Nat.succ 0) = false
    rw [Nat.testBit_succ, Nat.testBit_zero]
    simp only [decide_eq_false_iff_not]
    omega
  have h1true : ∀ x : ℕ, 2 ≤ x % 4 → Nat.testBit x 1 = true := by
    intro x hx
    show Nat.testBit x (Nat.succ 0) = true
    rw [Nat.testBit_succ, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    omega
  have h2bit : ∀ i : ℕ, Nat.testBit 2 i = decide (i = 1) := by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        show Nat.testBit 2 (Nat.succ (Nat.succ i)) = false
        rw [Nat.testBit_succ, Nat.testBit_succ]
        simp
  have hp_iff : ∀ x : ℕ, (∀ j, P14967302024397591046.f1 j ≠ x) ↔ x % 4 < 2 := by
    intro x
    constructor
    · intro h
      by_contra hx
      push Not at hx
      refine h x ?_
      rw [hf1]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [show Nat.lor 2 x = 2 ||| x from rfl, Nat.testBit_lor, h2bit i]
      by_cases hi : i = 1
      · subst hi
        simp [h1true x hx]
      · simp [hi]
    · intro hx j
      rw [hf1]
      intro heq
      have htb := congrArg (fun y : ℕ => Nat.testBit y 1) heq
      rw [show Nat.lor 2 j = 2 ||| j from rfl, Nat.testBit_lor] at htb
      have h2one : Nat.testBit 2 1 = true := by
        rw [h2bit 1]
        rfl
      rw [h2one, h1false x hx] at htb
      simp at htb
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P14967302024397591046.f1 j ≠ x) m =
      2 * (m / 4) + min (m % 4) 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : ∀ j, P14967302024397591046.f1 j ≠ m
      · rw [if_pos hm]
        have hlt : m % 4 < 2 := (hp_iff m).mp hm
        omega
      · rw [if_neg hm]
        have hge : 2 ≤ m % 4 := by
          by_contra hlt
          push Not at hlt
          exact hm ((hp_iff m).mpr hlt)
        omega
  have ha_eq : ∀ k : ℕ, P14967302024397591046.a k =
      ⌈((Nat.nth (fun x => ∀ j, P14967302024397591046.f1 j ≠ x) k : ℚ) - (k : ℚ) / 4)⌉ := by
    intro k
    simp only [P14967302024397591046.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hpC : ∀ j, P14967302024397591046.f1 j ≠ n + 2 * (n / 2) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P14967302024397591046.f1 j ≠ x)
      (n + 2 * (n / 2)) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P14967302024397591046.f1 j ≠ x) n =
      n + 2 * (n / 2) := by
    have h := Nat.nth_count (p := fun x => ∀ j, P14967302024397591046.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  rw [ha_eq n, hnth]
  have hrhs : A047377 (n + 1) =
      ((n : ℤ) + 1) + ⌊(n : ℚ) / 2⌋ + ⌊((n : ℤ) - 2 : ℚ) / 4⌋ := rfl
  rw [hrhs]
  have hex : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨q, r, hr_lt, hn_eq⟩ := hex
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.zero_le q
  have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrcases with rfl | rfl | rfl | rfl
  · have hnQ : (n : ℚ) = 4 * (q : ℚ) := by exact_mod_cast hn_eq
    have hnZ : (n : ℤ) = 4 * (q : ℤ) := by exact_mod_cast hn_eq
    have hd2 : n / 2 = 2 * q := by omega
    have hd2Q : ((n / 2 : ℕ) : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hd2
    have hceil : ⌈(((n + 2 * (n / 2) : ℕ) : ℚ) - (n : ℚ) / 4)⌉ =
        7 * (q : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      rw [hnQ, hd2Q]
      constructor <;> linarith
    have hf1 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    have hf2 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    rw [hceil, hf1, hf2]
    omega
  · have hnQ : (n : ℚ) = 4 * (q : ℚ) + 1 := by exact_mod_cast hn_eq
    have hnZ : (n : ℤ) = 4 * (q : ℤ) + 1 := by exact_mod_cast hn_eq
    have hd2 : n / 2 = 2 * q := by omega
    have hd2Q : ((n / 2 : ℕ) : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hd2
    have hceil : ⌈(((n + 2 * (n / 2) : ℕ) : ℚ) - (n : ℚ) / 4)⌉ =
        7 * (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      rw [hnQ, hd2Q]
      constructor <;> linarith
    have hf1 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    have hf2 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    rw [hceil, hf1, hf2]
    omega
  · have hnQ : (n : ℚ) = 4 * (q : ℚ) + 2 := by exact_mod_cast hn_eq
    have hnZ : (n : ℤ) = 4 * (q : ℤ) + 2 := by exact_mod_cast hn_eq
    have hd2 : n / 2 = 2 * q + 1 := by omega
    have hd2Q : ((n / 2 : ℕ) : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hd2
    have hceil : ⌈(((n + 2 * (n / 2) : ℕ) : ℚ) - (n : ℚ) / 4)⌉ =
        7 * (q : ℤ) + 4 := by
      rw [Int.ceil_eq_iff]
      push_cast
      rw [hnQ, hd2Q]
      constructor <;> linarith
    have hf1 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    have hf2 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    rw [hceil, hf1, hf2]
    omega
  · have hnQ : (n : ℚ) = 4 * (q : ℚ) + 3 := by exact_mod_cast hn_eq
    have hnZ : (n : ℤ) = 4 * (q : ℤ) + 3 := by exact_mod_cast hn_eq
    have hd2 : n / 2 = 2 * q + 1 := by omega
    have hd2Q : ((n / 2 : ℕ) : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hd2
    have hceil : ⌈(((n + 2 * (n / 2) : ℕ) : ℚ) - (n : ℚ) / 4)⌉ =
        7 * (q : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      push_cast
      rw [hnQ, hd2Q]
      constructor <;> linarith
    have hf1 : ⌊(n : ℚ) / 2⌋ = 2 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    have hf2 : ⌊((n : ℤ) - 2 : ℚ) / 4⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [hnQ]
      constructor <;> linarith
    rw [hceil, hf1, hf2]
    omega
