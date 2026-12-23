import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(1, n)]-round(n/4)` -/
theorem A047298.P16483988528702407650.correct : A047298.P16483988528702407650.Spec := by
  intro n
  have hf' : ∀ k r : ℕ, r < 2 → P16483988528702407650.f1 (2 * k + r) = 2 * k + (1 - r) := by
    intro k r hr
    simp only [P16483988528702407650.f1, SequenceMachineLib.memo_apply]
    have hdiv2 : (1 ^^^ (2 * k + r)) / 2 ^ 1 = k := by
      first
        | rw [Nat.xor_div_two_pow]
        | rw [Nat.div_two_pow_xor]
        | rw [Nat.xor_div_pow_two]
      have e : (2 * k + r) / 2 ^ 1 = k := by omega
      rw [e]
      simp
    have hdiv : (1 ^^^ (2 * k + r)) / 2 = k := by
      simpa using hdiv2
    have hmod2 : (1 ^^^ (2 * k + r)) % 2 ^ 1 = 1 ^^^ r := by
      first
        | rw [Nat.xor_mod_two_pow]
        | rw [Nat.mod_two_pow_xor]
        | rw [Nat.xor_mod_pow_two]
      have e : (2 * k + r) % 2 ^ 1 = r := by omega
      have e1 : (1 : ℕ) % 2 ^ 1 = 1 := by decide
      rw [e, e1]
    have hmod : (1 ^^^ (2 * k + r)) % 2 = 1 ^^^ r := by
      simpa using hmod2
    have hval : (1 : ℕ) ^^^ r = 1 - r := by
      interval_cases r <;> decide
    rw [hval] at hmod
    have hdecomp := Nat.div_add_mod (1 ^^^ (2 * k + r)) 2
    rw [hdiv, hmod] at hdecomp
    exact hdecomp.symm
  have hf_any : ∀ m : ℕ, P16483988528702407650.f1 m = 2 * (m / 2) + (1 - m % 2) := by
    intro m
    have h := hf' (m / 2) (m % 2) (by omega)
    rwa [show 2 * (m / 2) + m % 2 = m by omega] at h
  have hf_even : ∀ k : ℕ, P16483988528702407650.f1 (2 * k) = 2 * k + 1 := by
    intro k
    rw [hf_any]
    have hd : (2 * k) / 2 = k := by omega
    have hm : (2 * k) % 2 = 0 := by omega
    rw [hd, hm]
  have hp : ∀ j : ℕ, (∀ l < j, P16483988528702407650.f1 l < P16483988528702407650.f1 j) ↔ j % 2 = 0 := by
    intro j
    constructor
    · intro hj
      by_contra hne
      have hl_lt : 2 * (j / 2) < j := by omega
      have hlt := hj _ hl_lt
      rw [hf_even, hf_any] at hlt
      omega
    · intro hj0 l hl
      rw [hf_any, hf_any]
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P16483988528702407650.f1 l < P16483988528702407650.f1 j) (2 * m) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have p0 : ∀ l < 2 * m, P16483988528702407650.f1 l < P16483988528702407650.f1 (2 * m) := (hp _).mpr (by omega)
      have p1 : ¬ ∀ l < 2 * m + 1, P16483988528702407650.f1 l < P16483988528702407650.f1 (2 * m + 1) := by
        intro h
        have h2 := (hp _).mp h
        omega
      have step : Nat.count (fun j => ∀ l < j, P16483988528702407650.f1 l < P16483988528702407650.f1 j) (2 * (m + 1)) = Nat.count (fun j => ∀ l < j, P16483988528702407650.f1 l < P16483988528702407650.f1 j) (2 * m) + 1 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.count_succ, if_neg p1, show 2 * m + 1 = (2 * m) + 1 by ring, Nat.count_succ, if_pos p0]
      rw [step, ih]
  have hInf : {x : ℕ | ∀ l < x, P16483988528702407650.f1 l < P16483988528702407650.f1 x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    exact ⟨2 * b + 2, (hp _).mpr (by omega), by omega⟩
  have hp2n : ∀ l < 2 * n, P16483988528702407650.f1 l < P16483988528702407650.f1 (2 * n) := (hp (2 * n)).mpr (by omega)
  have hnth : Nat.nth (fun j => ∀ l < j, P16483988528702407650.f1 l < P16483988528702407650.f1 j) n = 2 * n := by
    have h1 : Nat.nth (fun j => ∀ l < j, P16483988528702407650.f1 l < P16483988528702407650.f1 j) (Nat.count (fun j => ∀ l < j, P16483988528702407650.f1 l < P16483988528702407650.f1 j) (2 * n)) = 2 * n := by
      apply Nat.nth_count <;> assumption
    rw [hcount n] at h1
    exact h1
  have hmain : P16483988528702407650.a n = ((2 * n + 1 : ℕ) : ℤ) - SequenceMachineLib.roundAway ((n : ℚ) / 4) := by
    simp only [P16483988528702407650.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth, hf_even]
  rw [hmain]
  simp only [A047298, P550719812268701662.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℕ, n = 4 * q + r ∧ r < 4 := ⟨n / 4, n % 4, by omega, by omega⟩
  interval_cases r
  · simp only [add_zero]
    have hinner : ⌈(7 * ((4 * q : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hround : SequenceMachineLib.roundAway (((4 * q : ℕ) : ℚ) / 4) = (q : ℤ) := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity), Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌈(((14 * (q : ℤ) + 1 : ℤ)) : ℚ) / 2⌉ = 7 * (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hinner, hround, houter]
    push_cast
    ring
  · have hinner : ⌈(7 * ((4 * q + 1 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hround : SequenceMachineLib.roundAway (((4 * q + 1 : ℕ) : ℚ) / 4) = (q : ℤ) := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity), Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌈(((14 * (q : ℤ) + 5 : ℤ)) : ℚ) / 2⌉ = 7 * (q : ℤ) + 3 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hinner, hround, houter]
    push_cast
    ring
  · have hinner : ⌈(7 * ((4 * q + 2 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 8 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hround : SequenceMachineLib.roundAway (((4 * q + 2 : ℕ) : ℚ) / 4) = (q : ℤ) + 1 := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity), Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌈(((14 * (q : ℤ) + 8 : ℤ)) : ℚ) / 2⌉ = 7 * (q : ℤ) + 4 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hinner, hround, houter]
    push_cast
    ring
  · have hinner : ⌈(7 * ((4 * q + 3 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 12 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hround : SequenceMachineLib.roundAway (((4 * q + 3 : ℕ) : ℚ) / 4) = (q : ℤ) + 1 := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity), Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have houter : ⌈(((14 * (q : ℤ) + 12 : ℤ)) : ℚ) / 2⌉ = 7 * (q : ℤ) + 6 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hinner, hround, houter]
    push_cast
    ring
