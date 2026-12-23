import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(record[xor(3, n)]/3+n)` -/
theorem A047282.P3278039179211170318.correct : A047282.P3278039179211170318.Spec := by
  intro n
  have hf' : ∀ k r : ℕ, r < 4 → P3278039179211170318.f1 (4 * k + r) = 4 * k + (3 - r) := by
    intro k r hr
    simp only [P3278039179211170318.f1, SequenceMachineLib.memo_apply]
    have hdiv : (3 ^^^ (4 * k + r)) / 4 = k := by
      have hdiv2 : (3 ^^^ (4 * k + r)) / 2 ^ 2 = k := by
        first
          | rw [Nat.xor_div_two_pow]
          | rw [Nat.div_two_pow_xor]
          | rw [Nat.xor_div_pow_two]
        have e : (4 * k + r) / 2 ^ 2 = k := by omega
        rw [e]
        simp
      simpa using hdiv2
    have hmod : (3 ^^^ (4 * k + r)) % 4 = 3 ^^^ r := by
      have hmod2 : (3 ^^^ (4 * k + r)) % 2 ^ 2 = 3 ^^^ r := by
        first
          | rw [Nat.xor_mod_two_pow]
          | rw [Nat.mod_two_pow_xor]
          | rw [Nat.xor_mod_pow_two]
        have e : (4 * k + r) % 2 ^ 2 = r := by omega
        have e3 : (3 : ℕ) % 2 ^ 2 = 3 := by decide
        rw [e, e3]
      simpa using hmod2
    have hval : (3 : ℕ) ^^^ r = 3 - r := by
      interval_cases r <;> decide
    rw [hval] at hmod
    have hdecomp := Nat.div_add_mod (3 ^^^ (4 * k + r)) 4
    rw [hdiv, hmod] at hdecomp
    exact hdecomp.symm
  have hf_any : ∀ m : ℕ, P3278039179211170318.f1 m = 4 * (m / 4) + (3 - m % 4) := by
    intro m
    have h := hf' (m / 4) (m % 4) (by omega)
    rwa [show 4 * (m / 4) + m % 4 = m by omega] at h
  have hf_mul4 : ∀ k : ℕ, P3278039179211170318.f1 (4 * k) = 4 * k + 3 := by
    intro k
    rw [hf_any]
    have hd : (4 * k) / 4 = k := by omega
    have hm : (4 * k) % 4 = 0 := by omega
    rw [hd, hm]
  have hp : ∀ j : ℕ, (∀ l < j, P3278039179211170318.f1 l < P3278039179211170318.f1 j) ↔ j % 4 = 0 := by
    intro j
    constructor
    · intro hj
      by_contra hne
      have hl_lt : 4 * (j / 4) < j := by omega
      have hlt := hj _ hl_lt
      rw [hf_mul4, hf_any] at hlt
      omega
    · intro hj0 l hl
      rw [hf_any, hf_any]
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P3278039179211170318.f1 l < P3278039179211170318.f1 j) (4 * m) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have p0 : ∀ l < 4 * m, P3278039179211170318.f1 l < P3278039179211170318.f1 (4 * m) := (hp _).mpr (by omega)
      have p1 : ¬ ∀ l < 4 * m + 1, P3278039179211170318.f1 l < P3278039179211170318.f1 (4 * m + 1) := by
        intro h
        have h2 := (hp _).mp h
        omega
      have p2 : ¬ ∀ l < 4 * m + 2, P3278039179211170318.f1 l < P3278039179211170318.f1 (4 * m + 2) := by
        intro h
        have h2 := (hp _).mp h
        omega
      have p3 : ¬ ∀ l < 4 * m + 3, P3278039179211170318.f1 l < P3278039179211170318.f1 (4 * m + 3) := by
        intro h
        have h2 := (hp _).mp h
        omega
      have step : Nat.count (fun j => ∀ l < j, P3278039179211170318.f1 l < P3278039179211170318.f1 j) (4 * (m + 1)) = Nat.count (fun j => ∀ l < j, P3278039179211170318.f1 l < P3278039179211170318.f1 j) (4 * m) + 1 := by
        rw [show 4 * (m + 1) = (4 * m + 3) + 1 by ring, Nat.count_succ, if_neg p3, show 4 * m + 3 = (4 * m + 2) + 1 by ring, Nat.count_succ, if_neg p2, show 4 * m + 2 = (4 * m + 1) + 1 by ring, Nat.count_succ, if_neg p1, show 4 * m + 1 = (4 * m) + 1 by ring, Nat.count_succ, if_pos p0]
      rw [step, ih]
  have hInf : {x : ℕ | ∀ l < x, P3278039179211170318.f1 l < P3278039179211170318.f1 x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    exact ⟨4 * b + 4, (hp _).mpr (by omega), by omega⟩
  have hp4n : ∀ l < 4 * n, P3278039179211170318.f1 l < P3278039179211170318.f1 (4 * n) := (hp (4 * n)).mpr (by omega)
  have hnth : Nat.nth (fun j => ∀ l < j, P3278039179211170318.f1 l < P3278039179211170318.f1 j) n = 4 * n := by
    have h1 : Nat.nth (fun j => ∀ l < j, P3278039179211170318.f1 l < P3278039179211170318.f1 j) (Nat.count (fun j => ∀ l < j, P3278039179211170318.f1 l < P3278039179211170318.f1 j) (4 * n)) = 4 * n := by
      apply Nat.nth_count <;> assumption
    rw [hcount n] at h1
    exact h1
  have hmain : P3278039179211170318.a n = SequenceMachineLib.roundAway (((4 * n + 3 : ℕ) : ℚ) / 3 + (n : ℚ)) := by
    simp only [P3278039179211170318.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth, hf_mul4]
  rw [hmain]
  simp only [A047282, P12566216436458773350.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  set t := ⌊((n : ℚ) + 1) / 3⌋ with ht_def
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℕ, n = 3 * q + r ∧ r < 3 := ⟨n / 3, n % 3, by omega, by omega⟩
  interval_cases r
  · have ht : t = (q : ℤ) := by
      rw [ht_def, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [ht]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have ht : t = (q : ℤ) := by
      rw [ht_def, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [ht]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have ht : t = (q : ℤ) + 1 := by
      rw [ht_def, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [ht]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
