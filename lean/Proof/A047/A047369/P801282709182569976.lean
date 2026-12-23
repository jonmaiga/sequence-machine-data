import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047353(n+1)-2]` -/
theorem A047369.P801282709182569976.correct : A047369.P801282709182569976.Spec := by
  classical
  have hb0 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hb1 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_succ]
    norm_num [Finset.sum_range_succ, hb0,
      show ([1, 1, 5] : List ℤ).getD 1 0 = 1 from rfl,
      show ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 from rfl]
  have hb2 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 2 = 8 := by
    rw [SequenceMachineLib.ogf_succ]
    norm_num [Finset.sum_range_succ, hb0, hb1,
      show ([1, 1, 5] : List ℤ).getD 2 0 = 5 from rfl,
      show ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 from rfl,
      show ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 from rfl]
  have hb : ∀ k : ℕ, SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] k =
      1 + 7 * ((k / 2 : ℕ) : ℤ) + ((k % 2 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 3
    · interval_cases k <;> simp [hb0, hb1, hb2]
    · have hk3 : 3 ≤ k := by omega
      have hrec := SequenceMachineLib.ogf_eq_lags [1, 1, 5] [1, -1, -1, 1] k
        (by show 3 ≤ k; omega) (by show 4 ≤ k + 1; omega)
      norm_num [Finset.sum_range_succ,
        show ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 from rfl,
        show ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 from rfl,
        show ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 from rfl] at hrec
      have h1 := ih (k - 1) (by omega)
      have h2 := ih (k - 2) (by omega)
      have h3 := ih (k - 3) (by omega)
      rw [h1, h2, h3] at hrec
      omega
  have hf : ∀ j : ℕ, P801282709182569976.f1 j =
      -1 + 7 * ((j / 2 : ℕ) : ℤ) + ((j % 2 : ℕ) : ℤ) := by
    intro j
    show SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] j - 2 =
      -1 + 7 * ((j / 2 : ℕ) : ℤ) + ((j % 2 : ℕ) : ℤ)
    rw [hb j]
    ring
  clear hb hb0 hb1 hb2
  have hp : ∀ x : ℕ, (∀ j : ℕ, P801282709182569976.f1 j ≠ (x : ℤ)) ↔
      1 ≤ x % 7 ∧ x % 7 ≤ 5 := by
    intro x
    have hdmZ : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + ((x % 7 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod x 7).symm
    constructor
    · intro hx
      have h7 : x % 7 < 7 := Nat.mod_lt _ (by norm_num)
      by_cases h0 : x % 7 = 0
      · exfalso
        apply hx (2 * (x / 7) + 1)
        rw [hf]
        have e1 : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        have e2 : (2 * (x / 7) + 1) % 2 = 1 := by omega
        rw [e1, e2]
        push_cast
        omega
      · by_cases h6 : x % 7 = 6
        · exfalso
          apply hx (2 * (x / 7) + 2)
          rw [hf]
          have e1 : (2 * (x / 7) + 2) / 2 = x / 7 + 1 := by omega
          have e2 : (2 * (x / 7) + 2) % 2 = 0 := by omega
          rw [e1, e2]
          push_cast
          omega
        · omega
    · intro hx j heq
      rw [hf j] at heq
      have hj2 : j % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
  clear hf
  have hcount : ∀ m : ℕ, Nat.count
      (fun x : ℕ => ∀ j : ℕ, P801282709182569976.f1 j ≠ (x : ℤ)) m =
      5 * (m / 7) + (m % 7 - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hm
      · have hbnd := (hp m).mp hm
        omega
      · have hbnd : ¬ (1 ≤ m % 7 ∧ m % 7 ≤ 5) := fun h => hm ((hp m).mpr h)
        omega
  intro n
  have hdm5 : 5 * (n / 5) + n % 5 = n := Nat.div_add_mod n 5
  have hr5 : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hT7 : (n + 1 + 2 * (n / 5)) / 7 = n / 5 := by omega
  have hT7m : (n + 1 + 2 * (n / 5)) % 7 = n % 5 + 1 := by omega
  have hTcount : Nat.count
      (fun x : ℕ => ∀ j : ℕ, P801282709182569976.f1 j ≠ (x : ℤ))
      (n + 1 + 2 * (n / 5)) = n := by
    rw [hcount, hT7, hT7m]
    omega
  have hpT : ∀ j : ℕ, P801282709182569976.f1 j ≠
      (((n + 1 + 2 * (n / 5)) : ℕ) : ℤ) := by
    rw [hp (n + 1 + 2 * (n / 5)), hT7m]
    omega
  have hnth : Nat.nth
      (fun x : ℕ => ∀ j : ℕ, P801282709182569976.f1 j ≠ (x : ℤ)) n =
      n + 1 + 2 * (n / 5) := by
    have h : Nat.nth
        (fun x : ℕ => ∀ j : ℕ, P801282709182569976.f1 j ≠ (x : ℤ))
        (Nat.count
          (fun x : ℕ => ∀ j : ℕ, P801282709182569976.f1 j ≠ (x : ℤ))
          (n + 1 + 2 * (n / 5))) =
        n + 1 + 2 * (n / 5) := Nat.nth_count hpT
    rw [hTcount] at h
    exact h
  have hfloor : ⌊(n : ℚ) / 5⌋ = ((n / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hdmQ : (n : ℚ) = 5 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ) := by
      exact_mod_cast hdm5.symm
    have h0 : (0 : ℚ) ≤ ((n % 5 : ℕ) : ℚ) := by positivity
    have h5 : ((n % 5 : ℕ) : ℚ) < 5 := by exact_mod_cast hr5
    have hcast : (((n / 5 : ℕ) : ℤ) : ℚ) = ((n / 5 : ℕ) : ℚ) := by norm_cast
    rw [hcast]
    constructor
    · rw [hdmQ]
      linarith
    · rw [hdmQ]
      linarith
  have htarget : (((n + 1 + 2 * (n / 5)) : ℕ) : ℤ) = A047369 (n + 1) := by
    have hR : A047369 (n + 1) = (n + 1 : ℤ) + 2 * ⌊(n : ℚ) / 5⌋ := rfl
    rw [hR, hfloor]
    push_cast
    ring
  have ha : P801282709182569976.a n = Nat.nth
      (fun x : ℕ => ∀ j : ℕ, P801282709182569976.f1 j ≠ (x : ℤ)) n := by
    simp only [P801282709182569976.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  rw [ha, hnth]
  exact htarget
