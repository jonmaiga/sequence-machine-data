import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=2` -/
theorem A047399.P17583328566488155643.correct : A047399.P17583328566488155643.Spec := by
  intro n
  have hf : ∀ k : ℕ, P17583328566488155643.f1 k =
      if k = 0 then 0 else if k % 3 = 0 then 2 else 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · interval_cases k
        · have hlen : (0 : ℕ) < ([0, 3, 3, 2] : List ℕ).length := by
            show (0 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 2]
            (fun n f1 => f1 (n - 3)) (n := 0) hlen
          simpa [P17583328566488155643.f1] using h
        · have hlen : (1 : ℕ) < ([0, 3, 3, 2] : List ℕ).length := by
            show (1 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 2]
            (fun n f1 => f1 (n - 3)) (n := 1) hlen
          simpa [P17583328566488155643.f1] using h
        · have hlen : (2 : ℕ) < ([0, 3, 3, 2] : List ℕ).length := by
            show (2 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 2]
            (fun n f1 => f1 (n - 3)) (n := 2) hlen
          simpa [P17583328566488155643.f1] using h
        · have hlen : (3 : ℕ) < ([0, 3, 3, 2] : List ℕ).length := by
            show (3 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 2]
            (fun n f1 => f1 (n - 3)) (n := 3) hlen
          simpa [P17583328566488155643.f1] using h
      · have hlen : ([0, 3, 3, 2] : List ℕ).length ≤ k := by
          show 4 ≤ k
          omega
        have h2 : P17583328566488155643.f1 k =
            P17583328566488155643.f1 (k - 3) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 3, 3, 2]
            (fun n f1 => f1 (n - 3)) (n := k) hlen
          simpa [P17583328566488155643.f1, show k - 3 < k by omega] using h
        have ih2 := ih (k - 3) (by omega)
        have hmod : (k - 3) % 3 = k % 3 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        rw [h2, ih2, if_neg hk30, if_neg hk0, hmod]
  have hs : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P17583328566488155643.f1 j =
      3 * n - n / 3 := by
    intro n
    induction n with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      show (∑ j ∈ Finset.range (k + 1 + 1), P17583328566488155643.f1 j) =
        3 * (k + 1) - (k + 1) / 3
      rw [Finset.sum_range_succ, ih]
      by_cases hmod : (k + 1) % 3 = 0
      · have hv : P17583328566488155643.f1 (k + 1) = 2 := by
          rw [hf (k + 1)]
          simp [hmod]
        rw [hv]
        omega
      · have hv : P17583328566488155643.f1 (k + 1) = 3 := by
          rw [hf (k + 1)]
          simp [hmod]
        rw [hv]
        omega
  have hr0 : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
  have hr3 : ((n % 3 : ℕ) : ℚ) < 3 := by
    exact_mod_cast Nat.mod_lt n (by norm_num)
  have hn_eq : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : n = 3 * (n / 3) + n % 3)
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have ha : P17583328566488155643.a n =
      ∑ j ∈ Finset.range (n + 1), P17583328566488155643.f1 j := by
    simp only [P17583328566488155643.a, SequenceMachineLib.memo_apply]
  have hle : n / 3 ≤ 3 * n := by omega
  have hb : A047399 (n + 1) = 3 * (n : ℤ) - ((n / 3 : ℕ) : ℤ) := by
    simp only [A047399, A047399.P14141221754204852956.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hfloor]
  rw [ha, hs n, hb, Nat.cast_sub hle]
  norm_cast
