import Prog.A034.A0341
import Proof.A111.A111857
import Mathlib.Tactic

open SequenceMachineLib

/-- The square root of `25 t^2 + 7 t + 1` is `5 t + 0.7...`. -/
private theorem floor_sqrt_witness (t : ℕ) (ht : 1 ≤ t) :
    ⌊10 * Real.sqrt ((25 * t ^ 2 + 7 * t + 1 : ℕ) : ℝ)⌋ = 50 * (t : ℤ) + 7 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · have h : (50 * (t : ℝ) + 7) / 10 ≤ Real.sqrt (25 * (t : ℝ) ^ 2 + 7 * t + 1) := by
      rw [Real.le_sqrt' (by positivity)]
      nlinarith
    linarith
  · have h : Real.sqrt (25 * (t : ℝ) ^ 2 + 7 * t + 1) < (50 * (t : ℝ) + 8) / 10 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    linarith

/-- Infinitely many numbers have a square root with 7 as its first digit after the point. -/
private theorem digit_seven_infinite :
    (Set.ofPred (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7)).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 25 * (t + 1) ^ 2 + 7 * (t + 1) + 1)
  · intro a b h
    simp only at h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · nlinarith
    · exact h1
    · nlinarith
  · intro t
    show ⌊10 * Real.sqrt ((25 * (t + 1) ^ 2 + 7 * (t + 1) + 1 : ℕ) : ℝ)⌋ % 10 = 7
    rw [floor_sqrt_witness (t + 1) (by omega)]
    push_cast
    omega

/-- The program gives the numbers with the digit 7 in order: it finds the first number up to which A111857 has
counted more than `n` of them. -/
private theorem program_eq_nth (n : ℕ) :
    A034103.P11758507857625773911.a n = Nat.nth (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) n := by
  have hmem := Nat.nth_mem_of_infinite digit_seven_infinite n
  have hcount := Nat.count_nth_of_infinite digit_seven_infinite n
  generalize Nat.nth (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) n = K at hmem hcount ⊢
  have h0 : ¬ (⌊10 * Real.sqrt ((0 : ℕ) : ℝ)⌋ % 10 = 7) := by simp
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := by
    rcases K with _ | k
    · exact absurd hmem h0
    · exact ⟨k, rfl⟩
  have hf : (fun j => (n : ℤ) < A034103.P11758507857625773911.f1 j) =
      fun j => n < Nat.count (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) (j + 2) := by
    funext j
    simp only [A034103.P11758507857625773911.f1, memo_apply, A111857.anchor (j + 1) (by omega)]
    norm_cast
  have key : Nat.nth (fun j => n < Nat.count (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) (j + 2)) 0 = k := by
    have hin : n < Nat.count (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) (k + 2) := by
      rw [Nat.count_succ, hcount]
      simp only [hmem, ↓reduceIte]
      omega
    rw [Nat.nth_zero]
    apply le_antisymm
    · exact Nat.sInf_le hin
    · apply le_csInf ⟨k, hin⟩
      intro j hj
      by_contra hlt
      have h1 : Nat.count (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) (j + 2) ≤ n := by
        rw [← hcount]
        exact Nat.count_monotone _ (by omega)
      have h2 : n < Nat.count (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) (j + 2) := hj
      omega
  simp only [A034103.P11758507857625773911.a, memo_apply, nth_eq]
  rw [hf, key]

/-- A034103 lists the numbers whose square root has 7 as its first digit after the point. -/
theorem A034103.anchor (n : ℕ) (hn : 1 ≤ n) :
    A034103 n = (Nat.nth (fun m : ℕ => ⌊10 * Real.sqrt (m : ℝ)⌋ % 10 = 7) (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [A034103, Nat.add_sub_cancel]
  exact_mod_cast program_eq_nth m
