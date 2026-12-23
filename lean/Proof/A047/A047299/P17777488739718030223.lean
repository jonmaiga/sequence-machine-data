import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1, a(4)=2, a(5)=1` -/
theorem A047299.P17777488739718030223.correct : A047299.P17777488739718030223.Spec := by
  intro n
  have hf0 : P17777488739718030223.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P17777488739718030223.f1] using h
  have hf1 : P17777488739718030223.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P17777488739718030223.f1] using h
  have hf2 : P17777488739718030223.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P17777488739718030223.f1] using h
  have hf3 : P17777488739718030223.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P17777488739718030223.f1] using h
  have hf4 : P17777488739718030223.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P17777488739718030223.f1] using h
  have hf5 : P17777488739718030223.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P17777488739718030223.f1] using h
  have hf_formula : ∀ k, P17777488739718030223.f1 k =
      if k = 0 then 0 else if k % 5 = 2 ∨ k % 5 = 4 then 2 else 1 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 6
    · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4, hf5]
    · have hk6 : 6 ≤ k := by omega
      have hrec : P17777488739718030223.f1 k =
          P17777488739718030223.f1 (k - 5) ^ P17777488739718030223.f1 (k - 1) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 1, 2, 1] : List ℕ)
          (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := k) (by simp; omega)
        have hlt1 : k - 5 < k := by omega
        have hlt2 : k - 1 < k := by omega
        simpa [P17777488739718030223.f1, hlt1, hlt2] using h
      rw [hrec, ih (k - 5) (by omega), ih (k - 1) (by omega)]
      have hmod : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by
        have hlt : k % 5 < 5 := Nat.mod_lt k (by norm_num)
        omega
      have hk0 : k ≠ 0 := by omega
      have hk50 : k - 5 ≠ 0 := by omega
      have hk10 : k - 1 ≠ 0 := by omega
      rcases hmod with hm | hm | hm | hm | hm
      · have e1 : (k - 5) % 5 = 0 := by omega
        have e2 : (k - 1) % 5 = 4 := by omega
        simp [hk0, hk50, hk10, hm, e1, e2]
      · have e1 : (k - 5) % 5 = 1 := by omega
        have e2 : (k - 1) % 5 = 0 := by omega
        simp [hk0, hk50, hk10, hm, e1, e2]
      · have e1 : (k - 5) % 5 = 2 := by omega
        have e2 : (k - 1) % 5 = 1 := by omega
        simp [hk0, hk50, hk10, hm, e1, e2]
      · have e1 : (k - 5) % 5 = 3 := by omega
        have e2 : (k - 1) % 5 = 2 := by omega
        simp [hk0, hk50, hk10, hm, e1, e2]
      · have e1 : (k - 5) % 5 = 4 := by omega
        have e2 : (k - 1) % 5 = 3 := by omega
        simp [hk0, hk50, hk10, hm, e1, e2]
  have hsum : ∀ n, ∑ j ∈ Finset.range (n + 1), P17777488739718030223.f1 j =
      (7 * n + 2) / 5 := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf_formula (n + 1)]
      have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
        have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
        omega
      rcases hmod with hm | hm | hm | hm | hm
      · have e : (n + 1) % 5 = 1 := by omega
        simp [e]; omega
      · have e : (n + 1) % 5 = 2 := by omega
        simp [e]; omega
      · have e : (n + 1) % 5 = 3 := by omega
        simp [e]; omega
      · have e : (n + 1) % 5 = 4 := by omega
        simp [e]; omega
      · have e : (n + 1) % 5 = 0 := by omega
        simp [e]; omega
  simp only [P17777488739718030223.a, A047299, A047299.P833141866872838248.a,
    SequenceMachineLib.memo_apply, add_tsub_cancel_right]
  rw [hsum n]
  symm
  rw [Int.floor_eq_iff]
  have h1 : 5 * ((7 * n + 2) / 5) ≤ 7 * n + 2 := by omega
  have h2 : 7 * n + 2 < 5 * (((7 * n + 2) / 5) + 1) := by omega
  have h1c : (5 : ℚ) * (((7 * n + 2) / 5 : ℕ) : ℚ) ≤ 7 * (n : ℚ) + 2 := by
    exact_mod_cast h1
  have h2c : 7 * (n : ℚ) + 2 < 5 * ((((7 * n + 2) / 5 : ℕ) : ℚ) + 1) := by
    exact_mod_cast h2
  constructor <;>
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one] <;>
    linarith
