import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[0, (n-2)*(n-2)%6]` -/
theorem A047252.P1148634050022696901.correct : A047252.P1148634050022696901.Spec := by
  unfold P1148634050022696901.Spec
  intro n
  have hform : ∀ m : ℕ, A047252.P1494296195459283499.a m = (6 * ((m / 5 : ℕ) : ℤ) + (if m % 5 < 2 then ((m % 5 : ℕ) : ℤ) else ((m % 5 : ℕ) : ℤ) + 1)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm6 : m < 6
      · interval_cases m <;> norm_num [A047252.P1494296195459283499.a, SequenceMachineLib.rec_of_lt]
      · have hm6' : 6 ≤ m := by omega
        have hrec : A047252.P1494296195459283499.a m = A047252.P1494296195459283499.a (m - 1) + A047252.P1494296195459283499.a (m - 5) - A047252.P1494296195459283499.a (m - 6) := by
          have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 3, 4, 5, 6] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by simp; omega)
          have c1 : m - 1 < m := by omega
          have c5 : m - 5 < m := by omega
          have c6 : m - 6 < m := by omega
          simp [c1, c5, c6] at h
          exact h
        rw [hrec, ih (m - 1) (by omega), ih (m - 5) (by omega), ih (m - 6) (by omega)]
        split_ifs <;> omega
  have hpred : (fun j => (P1148634050022696901.f1 j : ℤ) < P1148634050022696901.f2 j) = (fun j => j % 6 ≠ 2) := by
    funext j
    simp only [P1148634050022696901.f1, P1148634050022696901.f2, SequenceMachineLib.memo_apply]
    apply propext
    by_cases hj : j < 2
    · interval_cases j <;> first | decide | norm_num
    · have hj2 : 2 ≤ j := by omega
      have h1 : ((j : ℤ) - 2) = (((j - 2 : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hj2]
        norm_num
      have htmod : Int.tmod ((j : ℤ) - 2) 6 = (((j - 2) % 6 : ℕ) : ℤ) := by
        rw [h1]
        first | rfl | simp
      rw [htmod, h1]
      constructor
      · intro h
        have hm : j % 6 ≠ 2 ↔ (j - 2) % 6 ≠ 0 := by omega
        rw [hm]
        intro hm0
        rw [hm0] at h
        simp at h
      · intro h
        have hm : (j - 2) % 6 ≠ 0 := by omega
        have htpos : 0 < j - 2 := by omega
        have hmpos : 0 < (j - 2) % 6 := by omega
        have hpos : 0 < (j - 2) * ((j - 2) % 6) := Nat.mul_pos htpos hmpos
        exact_mod_cast hpos
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 6 → Nat.count (fun j => j % 6 ≠ 2) (6 * k + N) = 5 * k + Nat.count (fun j => j % 6 ≠ 2) N := by
    intro k
    induction k with
    | zero =>
      intro N _
      simp
    | succ k ih =>
      intro N hN
      have ihN := ih N hN
      rw [show 6 * (k + 1) + N = (6 * k + N) + 1 + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.count_succ]
      rw [ihN]
      have hm : ∀ t : ℕ, (6 * k + N + t) % 6 = (N + t) % 6 := by
        intro t
        rw [show 6 * k + N + t = (N + t) + 6 * k by ring, Nat.add_mul_mod_self_left]
      have hm0 : (6 * k + N) % 6 = N % 6 := by
        have h := hm 0
        simpa using h
      simp only [hm0, hm]
      interval_cases N <;> norm_num [Nat.count_succ] <;> omega
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := by
    refine ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hs_lt : (if r < 2 then r else r + 1) < 6 := by
    split <;> omega
  have hs_ne : (if r < 2 then r else r + 1) ≠ 2 := by
    split <;> omega
  have hcount_s : Nat.count (fun j => j % 6 ≠ 2) (if r < 2 then r else r + 1) = r := by
    interval_cases r <;> decide
  have hp_val : (fun j => j % 6 ≠ 2) (6 * q + (if r < 2 then r else r + 1)) := by
    show (6 * q + (if r < 2 then r else r + 1)) % 6 ≠ 2
    have hmod : ∀ s : ℕ, (6 * q + s) % 6 = s % 6 := by
      intro s
      rw [show 6 * q + s = s + 6 * q by ring, Nat.add_mul_mod_self_left]
    rw [hmod, Nat.mod_eq_of_lt hs_lt]
    exact hs_ne
  have hcount_val : Nat.count (fun j => j % 6 ≠ 2) (6 * q + (if r < 2 then r else r + 1)) = n := by
    have hc := hcount q (if r < 2 then r else r + 1) (le_of_lt hs_lt)
    rw [hcount_s] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => j % 6 ≠ 2) n = 6 * q + (if r < 2 then r else r + 1) := by
    have h : Nat.nth (fun j => j % 6 ≠ 2) (Nat.count (fun j => j % 6 ≠ 2) (6 * q + (if r < 2 then r else r + 1))) = 6 * q + (if r < 2 then r else r + 1) := Nat.nth_count hp_val
    rwa [hcount_val] at h
  have ha : (P1148634050022696901.a n : ℤ) = (Nat.nth (fun j => j % 6 ≠ 2) n : ℤ) := by
    simp only [P1148634050022696901.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hpred]
  rw [ha, hnth]
  simp only [A047252, add_tsub_cancel_right]
  rw [hform n]
  have hndiv : n / 5 = q := by omega
  have hnmod : n % 5 = r := by omega
  rw [hndiv, hnmod]
  by_cases hr2 : r < 2
  · have hs : (if r < 2 then r else r + 1) = r := if_pos hr2
    have hif : (if r < 2 then ((r : ℕ) : ℤ) else ((r : ℕ) : ℤ) + 1) = ((r : ℕ) : ℤ) := if_pos hr2
    rw [hs, hif]
    push_cast
    ring
  · have hs : (if r < 2 then r else r + 1) = r + 1 := if_neg hr2
    have hif : (if r < 2 then ((r : ℕ) : ℤ) else ((r : ℕ) : ℤ) + 1) = ((r : ℕ) : ℤ) + 1 := if_neg hr2
    rw [hs, hif]
    push_cast
    ring
