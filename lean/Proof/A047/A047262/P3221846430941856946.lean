import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[and(1, n+1)+3*n]` -/
theorem A047262.P3221846430941856946.correct : A047262.P3221846430941856946.Spec := by
  classical
  have hland : ∀ j : ℕ, Nat.land 1 (j + 1) = (j + 1) % 2 := by
    intro j
    first
      | omega
      | simp
      | simp [Nat.land_comm]
  have hf : ∀ j : ℕ, A047262.P3221846430941856946.f1 j = 3 * j + (j + 1) % 2 := by
    intro j
    simp only [A047262.P3221846430941856946.f1, SequenceMachineLib.memo_apply]
    rw [hland j]
    omega
  have hiff : ∀ x : ℕ, (∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ x) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hx1
        exact hx (2 * (x / 6)) (by rw [hf (2 * (x / 6))]; omega)
      · intro hx3
        exact hx (2 * (x / 6) + 1) (by rw [hf (2 * (x / 6) + 1)]; omega)
    · intro hx j hj
      rw [hf j] at hj
      by_cases hjp : j % 2 = 0
      · exact hx.1 (by omega)
      · exact hx.2 (by omega)
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ x) m = m - (m + 4) / 6 - (m + 2) / 6 := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases h1 : m % 6 = 1
      · have hp : ¬ ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ m := fun h => ((hiff m).mp h).1 h1
        rw [if_neg hp]
        omega
      · by_cases h3 : m % 6 = 3
        · have hp : ¬ ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ m := fun h => ((hiff m).mp h).2 h3
          rw [if_neg hp]
          omega
        · have hp : ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ m := (hiff m).mpr ⟨h1, h3⟩
          rw [if_pos hp]
          omega
  have hE_pred : ∀ n : ℕ, ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ 6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) := by
    intro n
    apply (hiff _).mpr
    by_cases h0 : n % 4 = 0
    · rw [if_pos h0]
      constructor <;> omega
    · by_cases h1 : n % 4 = 1
      · rw [if_neg h0, if_pos h1]
        constructor <;> omega
      · by_cases h2 : n % 4 = 2
        · rw [if_neg h0, if_neg h1, if_pos h2]
          constructor <;> omega
        · rw [if_neg h0, if_neg h1, if_neg h2]
          constructor <;> omega
  have hcount_E : ∀ n : ℕ, Nat.count (fun x : ℕ => ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ x) (6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5)) = n := by
    intro n
    rw [hcount]
    by_cases h0 : n % 4 = 0
    · rw [if_pos h0]
      omega
    · by_cases h1 : n % 4 = 1
      · rw [if_neg h0, if_pos h1]
        omega
      · by_cases h2 : n % 4 = 2
        · rw [if_neg h0, if_neg h1, if_pos h2]
          omega
        · rw [if_neg h0, if_neg h1, if_neg h2]
          omega
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ x) n = 6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) := by
    intro n
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j : ℕ, A047262.P3221846430941856946.f1 j ≠ x) (hE_pred n)
    rw [hcount_E n] at h
    exact h
  have hr0 : A047262.P17301446676815896594.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 4) + 6) (n := 0) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hr1 : A047262.P17301446676815896594.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 4) + 6) (n := 1) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hr2 : A047262.P17301446676815896594.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 4) + 6) (n := 2) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hr3 : A047262.P17301446676815896594.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 4) + 6) (n := 3) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hrec_aux : ∀ N n : ℕ, n < N → A047262.P17301446676815896594.a n = 6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) := by
    intro N
    induction N with
    | zero =>
      intro n hn
      omega
    | succ N ihN =>
      intro n hn
      by_cases hn4 : n < 4
      · interval_cases n <;> norm_num [hr0, hr1, hr2, hr3]
      · have hstep : A047262.P17301446676815896594.a n = A047262.P17301446676815896594.a (n - 4) + 6 := by
          have hle : ([0, 2, 4, 5] : List ℕ).length ≤ n := by
            simp only [List.length_cons, List.length_nil]
            omega
          have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 4) + 6) hle
          simp only [A047262.P17301446676815896594.a]
          rw [h]
          simp [show n - 4 < n by omega]
        rw [hstep, ihN (n - 4) (by omega)]
        by_cases h0 : n % 4 = 0
        · have h0' : (n - 4) % 4 = 0 := by omega
          rw [if_pos h0', if_pos h0]
          omega
        · by_cases h1 : n % 4 = 1
          · have h0' : ¬ (n - 4) % 4 = 0 := by omega
            have h1' : (n - 4) % 4 = 1 := by omega
            rw [if_neg h0', if_pos h1', if_neg h0, if_pos h1]
            omega
          · by_cases h2 : n % 4 = 2
            · have h0' : ¬ (n - 4) % 4 = 0 := by omega
              have h1' : ¬ (n - 4) % 4 = 1 := by omega
              have h2' : (n - 4) % 4 = 2 := by omega
              rw [if_neg h0', if_neg h1', if_pos h2', if_neg h0, if_neg h1, if_pos h2]
              omega
            · have h0' : ¬ (n - 4) % 4 = 0 := by omega
              have h1' : ¬ (n - 4) % 4 = 1 := by omega
              have h2' : ¬ (n - 4) % 4 = 2 := by omega
              rw [if_neg h0', if_neg h1', if_neg h2', if_neg h0, if_neg h1, if_neg h2]
              omega
  have hrec : ∀ n : ℕ, A047262.P17301446676815896594.a n = 6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) := fun n => hrec_aux (n + 1) n (by omega)
  intro n
  have ha : A047262.P3221846430941856946.a n = 6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) := by
    simp only [A047262.P3221846430941856946.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  have hR : A047262 (n + 1) = ((6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) : ℕ) : ℤ) := by
    simp only [A047262]
    rw [show n + 1 - 1 = n by omega, hrec n]
  rw [ha, hR]
