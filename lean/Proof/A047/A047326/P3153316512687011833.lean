import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=3, a(1)=4` -/
theorem A047326.P3153316512687011833.correct : A047326.P3153316512687011833.Spec := by
  classical
  set c : ℕ → ℕ := fun n => 7 * (n / 5) + n % 5 + 2 * ((n % 5) / 3) with hc_def
  have hc_form : ∀ n, c n = 7 * (n / 5) + n % 5 + 2 * ((n % 5) / 3) := by
    intro n
    simp only [hc_def]
  have hf0 : P3153316512687011833.f1 0 = 3 := by
    have h0 := SequenceMachineLib.rec_of_lt ([3, 4] : List ℕ) (fun n f => 7 + f (n - 2)) (n := 0) (by simp)
    unfold P3153316512687011833.f1
    rw [h0]
    simp
  have hf1 : P3153316512687011833.f1 1 = 4 := by
    have h1 := SequenceMachineLib.rec_of_lt ([3, 4] : List ℕ) (fun n f => 7 + f (n - 2)) (n := 1) (by simp)
    unfold P3153316512687011833.f1
    rw [h1]
    simp
  have hf_step : ∀ n, P3153316512687011833.f1 (n + 2) = 7 + P3153316512687011833.f1 n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([3, 4] : List ℕ) (fun n f => 7 + f (n - 2)) (n := n + 2) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P3153316512687011833.f1
    rw [hrec]
    simp
  have heven : ∀ k, P3153316512687011833.f1 (2 * k) = 3 + 7 * k := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hf_step (2 * k), ih]
      ring
  have hodd : ∀ k, P3153316512687011833.f1 (2 * k + 1) = 4 + 7 * k := by
    intro k
    induction k with
    | zero => simp [hf1]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hf_step (2 * k + 1), ih]
      ring
  have hp_iff : ∀ x, (∀ j, P3153316512687011833.f1 j ≠ x) ↔ x % 7 ≠ 3 ∧ x % 7 ≠ 4 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        apply hx (2 * (x / 7))
        rw [heven]
        omega
      · intro hmod
        apply hx (2 * (x / 7) + 1)
        rw [hodd]
        omega
    · intro hx j h_eq
      have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj2 with hj2 | hj2
      · have hj : j = 2 * (j / 2) := by omega
        rw [hj, heven] at h_eq
        exact hx.1 (by omega)
      · have hj : j = 2 * (j / 2) + 1 := by omega
        rw [hj, hodd] at h_eq
        exact hx.2 (by omega)
  have hp_c : ∀ n, ∀ j, P3153316512687011833.f1 j ≠ c n := by
    intro n
    rw [hp_iff (c n)]
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr <;> rw [hc_form n, hr] <;> constructor <;> omega
  have hc5 : ∀ k, c (k + 5) = c k + 7 := by
    intro k
    rw [hc_form (k + 5), hc_form k]
    omega
  have hc_rec : ∀ n, 6 ≤ n → (c n : ℤ) = (c (n - 1) : ℤ) + (c (n - 5) : ℤ) - (c (n - 6) : ℤ) := by
    intro n hn
    have h1 : c (n - 1) = c (n - 6) + 7 := by
      have h := hc5 (n - 6)
      rw [show n - 6 + 5 = n - 1 by omega] at h
      exact h
    have h2 : c n = c (n - 5) + 7 := by
      have h := hc5 (n - 5)
      rw [show n - 5 + 5 = n by omega] at h
      exact h
    rw [h2, h1]
    push_cast
    ring
  have hcnt0 : Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) 0 = 0 := by simp
  have hcnt1 : Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 by omega, Nat.count_succ, hcnt0]
    simp [hp_iff]
  have hcnt2 : Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 by omega, Nat.count_succ, hcnt1]
    simp [hp_iff]
  have hcnt3 : Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) 3 = 3 := by
    rw [show (3 : ℕ) = 2 + 1 by omega, Nat.count_succ, hcnt2]
    simp [hp_iff]
  have hcnt4 : Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) 4 = 3 := by
    rw [show (4 : ℕ) = 3 + 1 by omega, Nat.count_succ, hcnt3]
    simp [hp_iff]
  have hcnt5 : Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) 5 = 3 := by
    rw [show (5 : ℕ) = 4 + 1 by omega, Nat.count_succ, hcnt4]
    simp [hp_iff]
  have hcnt6 : Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) 6 = 4 := by
    rw [show (6 : ℕ) = 5 + 1 by omega, Nat.count_succ, hcnt5]
    simp [hp_iff]
  have hcount7 : ∀ x, Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) (x + 7) = Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) x + 5 := by
    intro x
    have hx7 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
    rw [show x + 7 = (x + 6) + 1 by ring, Nat.count_succ,
      show x + 6 = (x + 5) + 1 by ring, Nat.count_succ,
      show x + 5 = (x + 4) + 1 by ring, Nat.count_succ,
      show x + 4 = (x + 3) + 1 by ring, Nat.count_succ,
      show x + 3 = (x + 2) + 1 by ring, Nat.count_succ,
      show x + 2 = (x + 1) + 1 by ring, Nat.count_succ,
      Nat.count_succ]
    have m1 : (x + 1) % 7 = (x % 7 + 1) % 7 := by omega
    have m2 : (x + 2) % 7 = (x % 7 + 2) % 7 := by omega
    have m3 : (x + 3) % 7 = (x % 7 + 3) % 7 := by omega
    have m4 : (x + 4) % 7 = (x % 7 + 4) % 7 := by omega
    have m5 : (x + 5) % 7 = (x % 7 + 5) % 7 := by omega
    have m6 : (x + 6) % 7 = (x % 7 + 6) % 7 := by omega
    rcases hx7 with hx | hx | hx | hx | hx | hx | hx <;> simp [hp_iff, m1, m2, m3, m4, m5, m6, hx] <;> omega
  have hcount_block : ∀ q t, Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) (7 * q + t) = 5 * q + Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) t := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 7 * (q + 1) + t = (7 * q + t) + 7 by ring, hcount7, ih]
      ring
  have hcount_c : ∀ n, Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) (c n) = n := by
    intro n
    have hc_eq2 : c n = 7 * (n / 5) + (n % 5 + 2 * ((n % 5) / 3)) := by
      rw [hc_form n]
      ring
    rw [hc_eq2, hcount_block (n / 5) (n % 5 + 2 * ((n % 5) / 3))]
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr
    · have hr2 : n % 5 + 2 * ((n % 5) / 3) = 0 := by omega
      rw [hr2, hcnt0]
      omega
    · have hr2 : n % 5 + 2 * ((n % 5) / 3) = 1 := by omega
      rw [hr2, hcnt1]
      omega
    · have hr2 : n % 5 + 2 * ((n % 5) / 3) = 2 := by omega
      rw [hr2, hcnt2]
      omega
    · have hr2 : n % 5 + 2 * ((n % 5) / 3) = 5 := by omega
      rw [hr2, hcnt5]
      omega
    · have hr2 : n % 5 + 2 * ((n % 5) / 3) = 6 := by omega
      rw [hr2, hcnt6]
      omega
  have ha_eq : ∀ n, P3153316512687011833.a n = c n := by
    intro n
    have hnth : Nat.nth (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) n = c n := by
      have h : Nat.nth (fun x => ∀ j, P3153316512687011833.f1 j ≠ x)
          (Nat.count (fun x => ∀ j, P3153316512687011833.f1 j ≠ x) (c n)) = c n :=
        Nat.nth_count (hp_c n)
      rw [hcount_c n] at h
      exact h
    unfold P3153316512687011833.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have haB : ∀ n, A047326.P10885686397017012037.a n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    unfold A047326.P10885686397017012037.a
    simp only [SequenceMachineLib.memo_apply]
  have hn0 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 0 0 = 0 := rfl
  have hn1 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hn2 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 2 0 = 1 := rfl
  have hn3 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 3 0 = 3 := rfl
  have hn4 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hn5 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hB0 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [hn0]
  have hB1 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hn1, hd1, hB0] <;> norm_num
  have hB2 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hn2, hd1, hd2, hB0, hB1] <;> norm_num
  have hB3 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hn3, hd1, hd2, hd3, hB0, hB1, hB2] <;> norm_num
  have hB4 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hn4, hd1, hd2, hd3, hd4, hB0, hB1, hB2, hB3] <;> norm_num
  have hB5 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hn5, hd1, hd2, hd3, hd4, hd5, hB0, hB1, hB2, hB3, hB4] <;> norm_num
  have hcB : ∀ n, (c n : ℤ) = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [hc_form, hB0, hB1, hB2, hB3, hB4, hB5] <;> norm_num
      · have hn6 : 6 ≤ n := by omega
        have hrec := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
        have hsum : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          rw [hrec]
          simp [Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6] <;> ring
        rw [hsum, ← ih (n - 1) (by omega), ← ih (n - 5) (by omega), ← ih (n - 6) (by omega)]
        exact hc_rec n hn6
  intro n
  rw [ha_eq n]
  unfold A047326
  rw [show n + 1 - 1 = n by omega, haB n]
  exact hcB n
