import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-5))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=2` -/
theorem A047226.P676408655940297883.correct : A047226.P676408655940297883.Spec := by
  intro n
  have h0 : P676408655940297883.f1 0 = 0 := by
    have hlen : (0 : ℕ) < ([0, 1, 1, 1, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 1, 2]
      (fun n f1 => f1 (n - 5)) (n := 0) hlen
    simpa [P676408655940297883.f1] using h
  have h1 : P676408655940297883.f1 1 = 1 := by
    have hlen : (1 : ℕ) < ([0, 1, 1, 1, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 1, 2]
      (fun n f1 => f1 (n - 5)) (n := 1) hlen
    simpa [P676408655940297883.f1] using h
  have h2 : P676408655940297883.f1 2 = 1 := by
    have hlen : (2 : ℕ) < ([0, 1, 1, 1, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 1, 2]
      (fun n f1 => f1 (n - 5)) (n := 2) hlen
    simpa [P676408655940297883.f1] using h
  have h3 : P676408655940297883.f1 3 = 1 := by
    have hlen : (3 : ℕ) < ([0, 1, 1, 1, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 1, 2]
      (fun n f1 => f1 (n - 5)) (n := 3) hlen
    simpa [P676408655940297883.f1] using h
  have h4 : P676408655940297883.f1 4 = 1 := by
    have hlen : (4 : ℕ) < ([0, 1, 1, 1, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 1, 2]
      (fun n f1 => f1 (n - 5)) (n := 4) hlen
    simpa [P676408655940297883.f1] using h
  have h5 : P676408655940297883.f1 5 = 2 := by
    have hlen : (5 : ℕ) < ([0, 1, 1, 1, 1, 2] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 1, 2]
      (fun n f1 => f1 (n - 5)) (n := 5) hlen
    simpa [P676408655940297883.f1] using h
  have hf : ∀ k : ℕ, P676408655940297883.f1 k =
      if k = 0 then 0 else if k % 5 = 0 then 2 else 1 := by
    intro k
    refine Nat.strong_induction_on k (fun k ih => ?_)
    by_cases hk : k < 6
    · interval_cases k <;> simp [h0, h1, h2, h3, h4, h5]
    · have hk6 : 6 ≤ k := by omega
      have hlen : ([0, 1, 1, 1, 1, 2] : List ℕ).length ≤ k := by
        show (6 : ℕ) ≤ k
        omega
      have hstep : P676408655940297883.f1 k = P676408655940297883.f1 (k - 5) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 1, 1, 2]
          (fun n f1 => f1 (n - 5)) (n := k) hlen
        simpa [P676408655940297883.f1, show k - 5 < k by omega] using h
      have hk0 : k ≠ 0 := by omega
      have hk50 : k - 5 ≠ 0 := by omega
      have hmod : (k - 5) % 5 = k % 5 := by omega
      rw [hstep, ih (k - 5) (by omega), hmod]
      by_cases hm : k % 5 = 0 <;> simp [hm, hk0, hk50]
  have hs : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), P676408655940297883.f1 j =
      6 * (m / 5) + m % 5 := by
    intro m
    induction m with
    | zero =>
      simp [h0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      have hk1 : k + 1 ≠ 0 := by omega
      by_cases hm : (k + 1) % 5 = 0 <;> simp [hm, hk1] <;> omega
  have ha : P676408655940297883.a n =
      ∑ j ∈ Finset.range (n + 1), P676408655940297883.f1 j := by
    simp only [P676408655940297883.a, SequenceMachineLib.memo_apply]
  rw [ha, hs n]
  simp only [A047226, A047226.P11855411915421839156.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hn_eq : n = 5 * (n / 5) + n % 5 := by omega
  have hmodlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  set q := n / 5 with hqdef
  set r := n % 5 with hrdef
  have hnq : (n : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by
    exact_mod_cast hn_eq
  have hrq : (r : ℚ) < 5 := by exact_mod_cast hmodlt
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
  symm
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [hnq, hrq, hr0]
