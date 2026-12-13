import Prog.A156.A1562

open SequenceMachineLib

/-! Facts about A156253 from its definition, the nested recursion `a(n-gcd(a(a(n-1)-1), 2))+1` with `a(0) = 1`: read
from position 0, `c m` is the index of the run that holds position m, and the length of run j is `gcd(c (j - 1), 2)`.
With `S k` the sum of the first k lengths, run k + 1 is the positions `S k ≤ m < S (k + 1)`, which is what the
recursion keeps: from the last position of a run it starts the next one, otherwise it stays in the run. -/

local notation "c" => A156253.P16782691293242481478.a

/-- The term at position i (A000002 (i + 1)). -/
private def K (i : ℕ) : ℕ := Nat.gcd (c i) 2

/-- The sum of the first k terms. -/
private def S (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, K i

private theorem K_pos (i : ℕ) : 1 ≤ K i := Nat.gcd_pos_of_pos_right _ (by norm_num)

private theorem K_le (i : ℕ) : K i ≤ 2 := Nat.gcd_le_right _ (by norm_num)

private theorem S_succ (k : ℕ) : S (k + 1) = S k + K k := Finset.sum_range_succ _ _

private theorem le_S (k : ℕ) : k ≤ S k := by
  induction k with
  | zero => simp [S]
  | succ k ih => rw [S_succ]; have := K_pos k; omega

private theorem S_mono : Monotone S :=
  monotone_nat_of_le_succ fun k => by rw [S_succ]; omega

private theorem c_zero : c 0 = 1 := by
  simp [A156253.P16782691293242481478.a, rec_of_lt]

private theorem K_zero : K 0 = 1 := by
  simp [K, c_zero]

private theorem c_succ (m : ℕ) (h : c m ≤ m + 1) :
    c (m + 1) = c (m + 1 - Nat.gcd (c (c m - 1)) 2) + 1 := by
  have hg : 0 < Nat.gcd (c (c m - 1)) 2 := Nat.gcd_pos_of_pos_right _ (by norm_num)
  have h1 : c m - 1 < m + 1 := by omega
  have h2 : m + 1 - Nat.gcd (c (c m - 1)) 2 < m + 1 := by omega
  simp only [A156253.P16782691293242481478.a] at h1 h2 ⊢
  rw [rec_of_le _ _ (by simp)]
  simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte, h1, h2]

/-- Every position is in a run. -/
private theorem exists_run (m : ℕ) : ∃ k, S k ≤ m ∧ m < S (k + 1) := by
  induction m with
  | zero => exact ⟨0, by simp [S], by rw [S_succ]; have := K_pos 0; simp [S]; omega⟩
  | succ m ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    by_cases h : m + 1 < S (k + 1)
    · exact ⟨k, by omega, h⟩
    · exact ⟨k + 1, by omega, by rw [S_succ (k + 1)]; have := K_pos (k + 1); omega⟩

/-- Run k + 1 is the positions from S k to S (k + 1) - 1. -/
private theorem c_eq (m : ℕ) : ∀ k, S k ≤ m → m < S (k + 1) → c m = k + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk hk'
    rcases m with _ | m
    · have := le_S k
      have : k = 0 := by omega
      subst this
      exact c_zero
    · by_cases hs : S k = m + 1
      · -- The first position of run k + 1, the previous one ends run k.
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have : k ≠ 0 := (by rintro rfl; simp [S] at hs); omega⟩
        rw [S_succ] at hs
        have hK := K_pos j
        have hm : c m = j + 1 := ih m (by omega) j (by omega) (by rw [S_succ]; omega)
        have hj := le_S j
        rw [c_succ m (by omega), hm, Nat.add_sub_cancel]
        have hstart : c (S j) = j + 1 := ih (S j) (by omega) j le_rfl (by rw [S_succ]; omega)
        have : m + 1 - Nat.gcd (c j) 2 = S j := by unfold K at hs; omega
        rw [this, hstart]
      · -- The second position of run k + 1, a run of 2's.
        have hm : c m = k + 1 := ih m (by omega) k (by omega) (by omega)
        have hk1 := le_S k
        rw [c_succ m (by omega), hm, Nat.add_sub_cancel]
        rw [S_succ] at hk'
        have h2 : K k = 2 := by have := K_le k; omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
          have : k ≠ 0 := by rintro rfl; rw [K_zero] at h2; omega
          omega⟩
        have hK := K_pos j
        have hprev : c (S (j + 1) - 1) = j + 1 :=
          ih _ (by omega) j (by rw [S_succ]; omega) (by rw [S_succ]; omega)
        have : Nat.gcd (c (j + 1)) 2 = 2 := h2
        have : m + 1 - Nat.gcd (c (j + 1)) 2 = S (j + 1) - 1 := by omega
        rw [this, hprev]

private theorem S_eq (k : ℕ) : S k = ∑ i ∈ Finset.range k, Int.gcd (A156253 (i + 1)) 2 := by
  simp only [S, K, A156253, Nat.add_sub_cancel]
  rfl

/-- Every position m, counted from 0, is in a run. The length of run i + 1 is gcd(A156253(i + 1), 2). -/
theorem A156253.run_exists (m : ℕ) : ∃ k, ∑ i ∈ Finset.range k, Int.gcd (A156253 (i + 1)) 2 ≤ m ∧
    m < ∑ i ∈ Finset.range (k + 1), Int.gcd (A156253 (i + 1)) 2 := by
  simpa only [S_eq] using exists_run m

/-- At a position of run k + 1 the sequence is k + 1. -/
theorem A156253.eq_of_run (m k : ℕ) (h : ∑ i ∈ Finset.range k, Int.gcd (A156253 (i + 1)) 2 ≤ m)
    (h' : m < ∑ i ∈ Finset.range (k + 1), Int.gcd (A156253 (i + 1)) 2) : A156253 (m + 1) = (k : ℤ) + 1 := by
  rw [← S_eq] at h h'
  simp only [A156253, Nat.add_sub_cancel]
  rw [c_eq m k h h']
  push_cast
  rfl
