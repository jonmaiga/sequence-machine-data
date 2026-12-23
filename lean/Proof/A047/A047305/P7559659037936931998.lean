import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=0, a(1)=1` -/
theorem A047305.P7559659037936931998.correct : A047305.P7559659037936931998.Spec := by
  classical
  have hf1_zero : P7559659037936931998.f1 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ)
      (fun n f1 => 7 + f1 (n - 2)) (n := 0) (by simp)
    unfold P7559659037936931998.f1
    rw [h0]
    simp
  have hf1_one : P7559659037936931998.f1 1 = 1 := by
    have h1 := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ)
      (fun n f1 => 7 + f1 (n - 2)) (n := 1) (by simp)
    unfold P7559659037936931998.f1
    rw [h1]
    simp
  have hf1_step : ∀ n, P7559659037936931998.f1 (n + 2) =
      7 + P7559659037936931998.f1 n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([0, 1] : List ℕ)
      (fun n f1 => 7 + f1 (n - 2)) (n := n + 2)
      (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P7559659037936931998.f1
    rw [hrec]
    simp
  have hf1_even : ∀ k, P7559659037936931998.f1 (2 * k) = 7 * k := by
    intro k
    induction k with
    | zero => simp [hf1_zero]
    | succ k ih =>
      have h : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h, hf1_step, ih]
      ring
  have hf1_odd : ∀ k, P7559659037936931998.f1 (2 * k + 1) = 7 * k + 1 := by
    intro k
    induction k with
    | zero => simp [hf1_one]
    | succ k ih =>
      have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [h, hf1_step, ih]
      ring
  have hf1_mod : ∀ k, P7559659037936931998.f1 k % 7 = 0 ∨
      P7559659037936931998.f1 k % 7 = 1 := by
    intro k
    rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      rw [show k = 2 * q by omega, hf1_even q]
      omega
    · right
      rw [show k = 2 * q + 1 by omega, hf1_odd q]
      omega
  have hP_iff : ∀ x, (∀ j, P7559659037936931998.f1 j ≠ x) ↔
      x % 7 ≠ 0 ∧ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hx0
        exact hx (2 * (x / 7)) (by rw [hf1_even]; omega)
      · intro hx1
        exact hx (2 * (x / 7) + 1) (by rw [hf1_odd]; omega)
    · intro hx j hj
      rcases hf1_mod j with h | h
      · exact hx.1 (by rw [← hj]; exact h)
      · exact hx.2 (by rw [← hj]; exact h)
  have hcount : ∀ n, Nat.count (fun x => ∀ j, P7559659037936931998.f1 j ≠ x)
      (7 * (n / 5) + 2 + n % 5) = n := by
    intro n
    induction n with
    | zero =>
      have hP0 : ¬ (fun x => ∀ j, P7559659037936931998.f1 j ≠ x) 0 := by
        show ¬ ∀ j, P7559659037936931998.f1 j ≠ 0
        rw [hP_iff]
        simp
      have hP1 : ¬ (fun x => ∀ j, P7559659037936931998.f1 j ≠ x) 1 := by
        show ¬ ∀ j, P7559659037936931998.f1 j ≠ 1
        rw [hP_iff]
        simp
      show Nat.count (fun x => ∀ j, P7559659037936931998.f1 j ≠ x) 2 = 0
      rw [Nat.count_succ, Nat.count_succ]
      simp [hP0, hP1]
    | succ n ih =>
      by_cases hr : n % 5 < 4
      · have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
        have he : 7 * ((n + 1) / 5) + 2 + (n + 1) % 5 =
            (7 * (n / 5) + 2 + n % 5) + 1 := by omega
        have hPe : ∀ j, P7559659037936931998.f1 j ≠
            (7 * (n / 5) + 2 + n % 5) := by
          rw [hP_iff]
          omega
        rw [he, Nat.count_succ]
        simp [hPe, ih]
      · have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
        have hr4 : n % 5 = 4 := by omega
        have he : 7 * ((n + 1) / 5) + 2 + (n + 1) % 5 =
            (((7 * (n / 5) + 2 + n % 5) + 1) + 1) + 1 := by omega
        have hPe : ∀ j, P7559659037936931998.f1 j ≠
            (7 * (n / 5) + 2 + n % 5) := by
          rw [hP_iff]
          omega
        have hnot1 : ¬ ∀ j, P7559659037936931998.f1 j ≠
            ((7 * (n / 5) + 2 + n % 5) + 1) := by
          rw [hP_iff]
          omega
        have hnot2 : ¬ ∀ j, P7559659037936931998.f1 j ≠
            (((7 * (n / 5) + 2 + n % 5) + 1) + 1) := by
          rw [hP_iff]
          omega
        rw [he, Nat.count_succ, Nat.count_succ, Nat.count_succ]
        simp [hPe, hnot1, hnot2, ih]
  have ha_eq : ∀ n, P7559659037936931998.a n =
      7 * (n / 5) + 2 + n % 5 := by
    intro n
    have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    have hPe : (fun x => ∀ j, P7559659037936931998.f1 j ≠ x)
        (7 * (n / 5) + 2 + n % 5) := by
      show ∀ j, P7559659037936931998.f1 j ≠ (7 * (n / 5) + 2 + n % 5)
      rw [hP_iff]
      omega
    have hnth := Nat.nth_count
      (p := fun x => ∀ j, P7559659037936931998.f1 j ≠ x) hPe
    rw [hcount n] at hnth
    unfold P7559659037936931998.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have ho0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_zero]
    norm_num
  have ho1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0] <;> decide
  have ho2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1] <;> decide
  have ho3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2] <;> decide
  have ho4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2, ho3] <;> decide
  have ho5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2, ho3, ho4] <;> decide
  have hogf : ∀ n, SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] n =
      ((7 * (n / 5) + 2 + n % 5 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [ho0, ho1, ho2, ho3, ho4, ho5]
      · have hlag : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] n =
            SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
              [1, -1, 0, 0, 0, -1, 1] (n - 1) +
            SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
              [1, -1, 0, 0, 0, -1, 1] (n - 5) -
            SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
              [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          rw [SequenceMachineLib.ogf_eq_lags [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] n
            (by simp only [List.length_cons, List.length_nil]; omega)
            (by simp only [List.length_cons, List.length_nil]; omega)]
          norm_num [Finset.sum_range_succ] <;> ring
        rw [hlag, ih (n - 1) (by omega), ih (n - 5) (by omega),
          ih (n - 6) (by omega)]
        have hnat : (7 * ((n - 1) / 5) + 2 + (n - 1) % 5) +
            (7 * ((n - 5) / 5) + 2 + (n - 5) % 5) =
            (7 * (n / 5) + 2 + n % 5) +
            (7 * ((n - 6) / 5) + 2 + (n - 6) % 5) := by omega
        have hcast : ((7 * ((n - 1) / 5) + 2 + (n - 1) % 5 : ℕ) : ℤ) +
            ((7 * ((n - 5) / 5) + 2 + (n - 5) % 5 : ℕ) : ℤ) =
            ((7 * (n / 5) + 2 + n % 5 : ℕ) : ℤ) +
            ((7 * ((n - 6) / 5) + 2 + (n - 6) % 5 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        omega
  intro n
  rw [ha_eq n]
  unfold A047305
  rw [show n + 1 - 1 = n by omega]
  unfold A047305.P12762120673703858608.a
  simp only [SequenceMachineLib.memo_apply]
  exact (hogf n).symm
