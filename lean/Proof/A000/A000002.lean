import Prog.A000.A0000
import Proof.A000.A000002.Facts
import Proof.A156.A156253.Facts

open SequenceMachineLib

/-! From the facts about the two definitions: a term of A000002 is gcd(A156253(n), 2), and A156253(n) is the index of
the run that holds n when the run lengths are these terms. -/

private theorem len_pos (i : ℕ) : 1 ≤ Int.gcd (A156253 (i + 1)) 2 :=
  Int.gcd_pos_of_ne_zero_right _ (by norm_num)

private theorem len_le (i : ℕ) : Int.gcd (A156253 (i + 1)) 2 ≤ 2 :=
  Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp (by exact_mod_cast Int.gcd_dvd_right (A156253 (i + 1)) 2))

/-- A000002 is the Kolakoski sequence: cut into consecutive blocks of lengths a(1), a(2), a(3), ..., the k-th block
consists of 1's for odd k and of 2's for even k. The blocks alternate, so they are the runs and a(k) is the length of
the k-th run. With a(1) = 1 and every term 1 or 2, this determines the sequence. -/
theorem A000002.anchor :
    A000002 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → A000002 n = 1 ∨ A000002 n = 2) ∧
      ∀ k n : ℕ, ∑ i ∈ Finset.Icc 1 (k - 1), A000002 i < (n : ℤ) → (n : ℤ) ≤ ∑ i ∈ Finset.Icc 1 k, A000002 i →
        A000002 n = if Odd k then 1 else 2 := by
  refine ⟨?_, fun n hn => ?_, fun k n h h' => ?_⟩
  · have h1 : A156253 1 = 1 := by
      simpa using A156253.eq_of_run 0 0 (by simp) (by simp)
    rw [A000002.eq_gcd 0, h1]
    rfl
  · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    rw [A000002.eq_gcd]
    have := len_pos i
    have := len_le i
    omega
  · rw [A000002.sum_eq] at h h'
    norm_cast at h h'
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
      have : k ≠ 0 := by rintro rfl; simp at h h'; omega
      omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    rw [A000002.eq_gcd, A156253.eq_of_run i j (by omega) (by omega)]
    have hc : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hc]
    show ((Nat.gcd (j + 1) 2 : ℕ) : ℤ) = _
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases Nat.even_or_odd (j + 1) with he | ho
    · simp [Nat.even_iff.mp he, Nat.not_odd_iff_even.mpr he]
    · simp [Nat.odd_iff.mp ho, ho]
