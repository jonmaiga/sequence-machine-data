import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, xor(2, n)]+n` -/
theorem A047238.P2178335731264413713.correct : A047238.P2178335731264413713.Spec := by
  unfold P2178335731264413713.Spec
  intro n
  have hpred : (fun j => P2178335731264413713.f1 j < P2178335731264413713.f2 j) =
      (fun j => j % 4 = 0 ∨ j % 4 = 1) := by
    funext j
    simp only [P2178335731264413713.f1, P2178335731264413713.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    have hmod_aux : Nat.xor 2 j % 4 = Nat.xor 2 (j % 4) := by
      have h : (2 ^^^ j) % (2 ^ 2) = (2 % (2 ^ 2)) ^^^ (j % (2 ^ 2)) :=
        Nat.xor_mod_two_pow
      simpa using h
    have hdiv_aux : Nat.xor 2 j / 4 = j / 4 := by
      have h : (2 ^^^ j) / (2 ^ 2) = (2 / (2 ^ 2)) ^^^ (j / (2 ^ 2)) :=
        Nat.xor_div_two_pow
      simpa using h
    obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 4 ∧ j = 4 * q + r := by
      refine ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), ?_⟩
      omega
    subst hj
    have hdivq : (4 * q + r) / 4 = q := by omega
    have hmodr : (4 * q + r) % 4 = r := by omega
    have hx : Nat.xor 2 (4 * q + r) = 4 * q + Nat.xor 2 r := by
      have h := Nat.div_add_mod (Nat.xor 2 (4 * q + r)) 4
      rw [hdiv_aux, hmod_aux, hdivq, hmodr] at h
      exact h.symm
    rw [hx, hmodr]
    interval_cases r <;> norm_num <;> omega
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 4 →
      Nat.count (fun j => j % 4 = 0 ∨ j % 4 = 1) (4 * k + N) =
        2 * k + Nat.count (fun j => j % 4 = 0 ∨ j % 4 = 1) N := by
    intro k
    induction k with
    | zero =>
      intro N _
      simp
    | succ k ih =>
      intro N hN
      have ihN := ih N hN
      rw [show 4 * (k + 1) + N = (4 * k + N) + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.count_succ]
      rw [ihN]
      have hm0 : (4 * k + N) % 4 = N % 4 := by omega
      have hm1 : (4 * k + N + 1) % 4 = (N + 1) % 4 := by omega
      have hm2 : (4 * k + N + 1 + 1) % 4 = (N + 1 + 1) % 4 := by omega
      have hm3 : (4 * k + N + 1 + 1 + 1) % 4 = (N + 1 + 1 + 1) % 4 := by omega
      simp only [hm0, hm1, hm2, hm3]
      interval_cases N <;> norm_num [Nat.count_succ] <;> ring
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 2 ∧ n = 2 * q + r := by
    refine ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hoff_count : Nat.count (fun j => j % 4 = 0 ∨ j % 4 = 1) r = r := by
    interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
  have hp_val : (fun j => j % 4 = 0 ∨ j % 4 = 1) (4 * q + r) := by
    show (4 * q + r) % 4 = 0 ∨ (4 * q + r) % 4 = 1
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · left
      omega
    · right
      omega
  have hcount_val : Nat.count (fun j => j % 4 = 0 ∨ j % 4 = 1)
      (4 * q + r) = n := by
    have hc := hcount q r (by omega)
    rw [hoff_count] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => j % 4 = 0 ∨ j % 4 = 1) n =
      4 * q + r := by
    have h : Nat.nth (fun j => j % 4 = 0 ∨ j % 4 = 1)
        (Nat.count (fun j => j % 4 = 0 ∨ j % 4 = 1) (4 * q + r)) =
        4 * q + r := Nat.nth_count hp_val
    rwa [hcount_val] at h
  have ha : (P2178335731264413713.a n : ℤ) =
      ((4 * q + r + n : ℕ) : ℤ) := by
    simp only [P2178335731264413713.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred, hnth]
  rw [ha]
  simp only [A047238, A047238.P14260397073045125418.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  interval_cases r
  · have hfloor : ⌊(3 * (n : ℚ)) / 2⌋ = 3 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      have hnq : (n : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hn_eq
      rw [hnq]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hfloor]
    omega
  · have hfloor : ⌊(3 * (n : ℚ)) / 2⌋ = 3 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      have hnq : (n : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hn_eq
      rw [hnq]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hfloor]
    omega
