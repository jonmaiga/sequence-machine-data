import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*or(1, n)+1+n]+floor(n/4)` -/
theorem A047388.P10706075795599319998.correct : A047388.P10706075795599319998.Spec := by
  classical
  have hlor : ∀ X : ℕ, Nat.lor 1 X = 2 * (X / 2) + 1 := by
    intro X
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ||| X).testBit i = (2 * (X / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hodd : Odd (2 * (X / 2) + 1) := ⟨X / 2, by ring⟩
      simp [hodd]
    | succ i =>
      have e1 : (2 * (X / 2) + 1) / 2 = X / 2 := by omega
      have e0 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, e1, e0]
      simp
  have hf1form : ∀ j, P10706075795599319998.f1 j = 4 * (j / 2) + 3 + j := by
    intro j
    simp only [P10706075795599319998.f1, SequenceMachineLib.memo_apply]
    rw [hlor]
    ring
  have hf1mod : ∀ j, (P10706075795599319998.f1 j) % 6 = 3 ∨
      (P10706075795599319998.f1 j) % 6 = 4 := by
    intro j
    rw [hf1form]
    have hj : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
    have hj2 : j % 2 < 2 := Nat.mod_lt j (by norm_num)
    omega
  have hp : ∀ x : ℕ, (∀ j, P10706075795599319998.f1 j ≠ x) ↔
      x % 6 ≠ 3 ∧ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro h
      refine ⟨fun hx3 => ?_, fun hx4 => ?_⟩
      · apply h (2 * (x / 6))
        have hdiv : (2 * (x / 6)) / 2 = x / 6 := by omega
        rw [hf1form, hdiv]
        have hxdecomp : 6 * (x / 6) + x % 6 = x := Nat.div_add_mod x 6
        omega
      · apply h (2 * (x / 6) + 1)
        have hdiv : (2 * (x / 6) + 1) / 2 = x / 6 := by omega
        rw [hf1form, hdiv]
        have hxdecomp : 6 * (x / 6) + x % 6 = x := Nat.div_add_mod x 6
        omega
    · intro h j hj
      have hjmod := hf1mod j
      rw [hj] at hjmod
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) m =
        4 * (m / 6) + min (m % 6) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P10706075795599319998.f1 j ≠ m
      · rw [if_pos hm]
        have hm3 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm3 : m % 6 = 3 ∨ m % 6 = 4 := by
          by_cases h3 : m % 6 = 3
          · exact Or.inl h3
          · refine Or.inr ?_
            by_contra h4
            exact hm ((hp m).mpr ⟨h3, h4⟩)
        omega
  have hinf : {x : ℕ | ∀ j, P10706075795599319998.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    omega
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    intro n
    have h1 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    have h2 : n < 4 * (n / 4 + 1) := by
      have hdm := Nat.div_add_mod n 4
      have hmod : n % 4 < 4 := Nat.mod_lt n (by norm_num)
      omega
    have h1Q : ((n / 4 : ℕ) : ℚ) ≤ (n : ℚ) / 4 := by
      have h1' : ((4 * (n / 4) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      push_cast at h1'
      linarith
    have h2Q : (n : ℚ) / 4 < ((n / 4 : ℕ) : ℚ) + 1 := by
      have h2' : (n : ℚ) < ((4 * (n / 4 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h2'
      linarith
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have ha : ∀ n, P10706075795599319998.a n =
      (Nat.nth (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) n : ℤ) +
        ⌊(n : ℚ) / 4⌋ := by
    intro n
    simp only [P10706075795599319998.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcE : ∀ n, P10706075795599319998.a n =
      7 * ((n / 4 : ℕ) : ℤ) +
        (if n % 4 = 3 then (5 : ℤ) else ((n % 4 : ℕ) : ℤ)) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hmmod := (hp _).mp hmem
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount] at hc
    have hlt : (Nat.nth (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) n) % 6 < 6 :=
      Nat.mod_lt _ (by norm_num)
    have hdisj : (Nat.nth (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) n) % 6 = 0 ∨
        (Nat.nth (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) n) % 6 = 1 ∨
        (Nat.nth (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) n) % 6 = 2 ∨
        (Nat.nth (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) n) % 6 = 5 := by
      omega
    have hNat : Nat.nth (fun x => ∀ j, P10706075795599319998.f1 j ≠ x) n + n / 4 =
        7 * (n / 4) + (if n % 4 = 3 then 5 else n % 4) := by
      rcases hdisj with hR | hR | hR | hR
      · have hn4 : n % 4 ≠ 3 := by omega
        rw [if_neg hn4]
        omega
      · have hn4 : n % 4 ≠ 3 := by omega
        rw [if_neg hn4]
        omega
      · have hn4 : n % 4 ≠ 3 := by omega
        rw [if_neg hn4]
        omega
      · have hn4 : n % 4 = 3 := by omega
        rw [if_pos hn4]
        omega
    rw [ha n, hfloor n]
    by_cases hn4 : n % 4 = 3
    · rw [if_pos hn4] at hNat
      rw [if_pos hn4]
      have hZ := congrArg (fun k : ℕ => (k : ℤ)) hNat
      push_cast at hZ
      omega
    · rw [if_neg hn4] at hNat
      rw [if_neg hn4]
      have hZ := congrArg (fun k : ℕ => (k : ℤ)) hNat
      push_cast at hZ
      omega
  have hBrec : ∀ n, 5 ≤ n → P13589031924745103338.a n =
      P13589031924745103338.a (n - 1) + P13589031924745103338.a (n - 4) -
        P13589031924745103338.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 2, 5, 7] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simp only [P13589031924745103338.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h4, h5]
  have hcRec : ∀ n, 5 ≤ n → P10706075795599319998.a n =
      P10706075795599319998.a (n - 1) + P10706075795599319998.a (n - 4) -
        P10706075795599319998.a (n - 5) := by
    intro n hn
    rw [hcE n, hcE (n - 1), hcE (n - 4), hcE (n - 5)]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
      omega
    rcases hmod with h | h | h | h
    · have e1 : (n - 1) % 4 = 3 := by omega
      have e5 : (n - 5) % 4 = 3 := by omega
      have en : n % 4 ≠ 3 := by omega
      have e4 : (n - 4) % 4 ≠ 3 := by omega
      rw [if_neg en, if_pos e1, if_neg e4, if_pos e5]
      omega
    · have en : n % 4 ≠ 3 := by omega
      have e1 : (n - 1) % 4 ≠ 3 := by omega
      have e4 : (n - 4) % 4 ≠ 3 := by omega
      have e5 : (n - 5) % 4 ≠ 3 := by omega
      rw [if_neg en, if_neg e1, if_neg e4, if_neg e5]
      omega
    · have en : n % 4 ≠ 3 := by omega
      have e1 : (n - 1) % 4 ≠ 3 := by omega
      have e4 : (n - 4) % 4 ≠ 3 := by omega
      have e5 : (n - 5) % 4 ≠ 3 := by omega
      rw [if_neg en, if_neg e1, if_neg e4, if_neg e5]
      omega
    · have en : n % 4 = 3 := by omega
      have e1 : (n - 1) % 4 ≠ 3 := by omega
      have e4 : (n - 4) % 4 = 3 := by omega
      have e5 : (n - 5) % 4 ≠ 3 := by omega
      rw [if_pos en, if_neg e1, if_pos e4, if_neg e5]
      omega
  have hmain : ∀ n, P10706075795599319998.a n = P13589031924745103338.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;>
          norm_num [hcE, P13589031924745103338.a, SequenceMachineLib.rec_of_lt]
      · have hn5 : 5 ≤ n := by omega
        rw [hcRec n hn5, hBrec n hn5, ih (n - 1) (by omega),
          ih (n - 4) (by omega), ih (n - 5) (by omega)]
  intro n
  rw [hmain n]
  simp [A047388]
