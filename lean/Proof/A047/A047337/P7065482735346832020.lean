import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=3` -/
theorem A047337.P7065482735346832020.correct : A047337.P7065482735346832020.Spec := by
  intro n
  have hf0 : P7065482735346832020.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P7065482735346832020.f1] using h
  have hf1 : P7065482735346832020.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P7065482735346832020.f1] using h
  have hf2 : P7065482735346832020.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P7065482735346832020.f1] using h
  have hf3 : P7065482735346832020.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P7065482735346832020.f1] using h
  have hf4 : P7065482735346832020.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P7065482735346832020.f1] using h
  have hf5 : P7065482735346832020.f1 5 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P7065482735346832020.f1] using h
  have h_rec : ∀ m, 6 ≤ m → P7065482735346832020.f1 m =
      P7065482735346832020.f1 (m - 5) ^ P7065482735346832020.f1 (m - 1) := by
    intro m hm
    have hlen : ([0, 1, 1, 1, 1, 3] : List ℕ).length ≤ m := by
      rw [show ([0, 1, 1, 1, 1, 3] : List ℕ).length = 6 from rfl]
      exact hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := m) hlen
    have hm5 : m - 5 < m := by omega
    have hm1 : m - 1 < m := by omega
    simpa [P7065482735346832020.f1, hm5, hm1] using h
  have hf_formula : ∀ k, P7065482735346832020.f1 k =
      if k = 0 then 0 else if k % 5 = 0 then 3 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk6 : k < 6
      · interval_cases k <;> norm_num [hf0, hf1, hf2, hf3, hf4, hf5]
      · have hk6' : 6 ≤ k := by omega
        rw [h_rec k hk6', ih (k - 5) (by omega), ih (k - 1) (by omega)]
        by_cases hmod : k % 5 = 0
        · have hk50 : k - 5 ≠ 0 := by omega
          have h5mod : (k - 5) % 5 = 0 := by omega
          have hk1 : k - 1 ≠ 0 := by omega
          have h1mod : (k - 1) % 5 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [hk50, h5mod, hk1, h1mod, hk0, hmod]
        · have hk50 : k - 5 ≠ 0 := by omega
          have h5mod : (k - 5) % 5 ≠ 0 := by omega
          have hk0 : k ≠ 0 := by omega
          simp [hk50, h5mod, hk0, hmod]
  have hsum : ∀ k, ∑ j ∈ Finset.range (k + 1), P7065482735346832020.f1 j =
      k + 2 * (k / 5) := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf_formula (k + 1)]
      by_cases hmod : (k + 1) % 5 = 0
      · have hk : k + 1 ≠ 0 := by omega
        have hdiv : (k + 1) / 5 = k / 5 + 1 := by omega
        rw [if_neg hk, if_pos hmod, hdiv]
        ring
      · have hk : k + 1 ≠ 0 := by omega
        have hdiv : (k + 1) / 5 = k / 5 := by omega
        rw [if_neg hk, if_neg hmod, hdiv]
        ring
  have hcalc_gen : ∀ q r : ℕ, r < 5 →
      ⌊(7 : ℚ) / 6 * (⌊(6 * ((5 * q + r : ℕ) : ℚ)) / 5⌋ : ℚ)⌋ =
        7 * (q : ℤ) + (r : ℤ) := by
    intro q r hr
    have hrq : (r : ℚ) < 5 := by exact_mod_cast hr
    have hrq0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hcast : ((5 * q + r : ℕ) : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by
      push_cast
      ring
    have hi : ⌊(6 * ((5 * q + r : ℕ) : ℚ)) / 5⌋ = 6 * (q : ℤ) + (r : ℤ) := by
      rw [hcast, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hi, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hn_eq : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  have hr5 : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  have hcalc_n : ⌊(7 : ℚ) / 6 * (⌊(6 * (n : ℚ)) / 5⌋ : ℚ)⌋ =
      7 * ((n / 5 : ℕ) : ℤ) + ((n % 5 : ℕ) : ℤ) := by
    have h := hcalc_gen (n / 5) (n % 5) hr5
    rw [← hn_eq] at h
    exact h
  have hnat_eq : n + 2 * (n / 5) = 7 * (n / 5) + n % 5 := by
    have h := Nat.div_add_mod n 5
    omega
  simp only [P7065482735346832020.a, A047337,
    A047337.P7049335754857642427.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hsum n, hcalc_n]
  exact_mod_cast hnat_eq
