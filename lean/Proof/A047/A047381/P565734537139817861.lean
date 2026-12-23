import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-fp[(2*n+1)/3+n]` -/
theorem A047381.P565734537139817861.correct : A047381.P565734537139817861.Spec := by
  show ∀ n, P565734537139817861.a n = A047381 (n + 1)
  have hinf : ∀ k : ℕ, {j | (k : ℚ) < P565734537139817861.f1 j}.Infinite := by
    intro k
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hmem : (max B k + 1) ∈ {j | (k : ℚ) < P565734537139817861.f1 j} := by
      show (k : ℚ) < P565734537139817861.f1 (max B k + 1)
      simp only [P565734537139817861.f1, SequenceMachineLib.memo_apply]
      have hle : k ≤ max B k + 1 := by omega
      have hleQ : (k : ℚ) ≤ ((max B k + 1 : ℕ) : ℚ) := by exact_mod_cast hle
      push_cast
      push_cast at hleQ
      linarith
    have hleB : max B k + 1 ≤ B := hB hmem
    omega
  have hb1 : ∀ k : ℕ, 3 * (k : ℤ) < 5 * (SequenceMachineLib.nth (fun j => (k : ℚ) < P565734537139817861.f1 j) 0 : ℤ) + 1 := by
    intro k
    generalize hm : SequenceMachineLib.nth (fun j => (k : ℚ) < P565734537139817861.f1 j) 0 = m
    rw [SequenceMachineLib.nth_eq] at hm
    have hpmraw := Nat.nth_mem_of_infinite (hinf k) 0
    rw [hm] at hpmraw
    have hpm : (k : ℚ) < P565734537139817861.f1 m := hpmraw
    simp only [P565734537139817861.f1, SequenceMachineLib.memo_apply] at hpm
    have hq : 3 * (k : ℚ) < 5 * (m : ℚ) + 1 := by linarith
    exact_mod_cast hq
  have hb2 : ∀ k : ℕ, 5 * (SequenceMachineLib.nth (fun j => (k : ℚ) < P565734537139817861.f1 j) 0 : ℤ) - 4 ≤ 3 * (k : ℤ) := by
    intro k
    generalize hm : SequenceMachineLib.nth (fun j => (k : ℚ) < P565734537139817861.f1 j) 0 = m
    rw [SequenceMachineLib.nth_eq] at hm
    by_cases hm0 : m = 0
    · simp only [hm0, Nat.cast_zero]
      omega
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hcountraw := Nat.count_nth_of_infinite (hinf k) 0
      rw [hm] at hcountraw
      have hcount : Nat.count (fun j => (k : ℚ) < P565734537139817861.f1 j) m = 0 := hcountraw
      have hnot : ¬ ((k : ℚ) < P565734537139817861.f1 (m - 1)) := by
        intro hp
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq, Nat.count_succ] at hcount
        simp [hp] at hcount
      have hle : P565734537139817861.f1 (m - 1) ≤ (k : ℚ) := not_lt.mp hnot
      simp only [P565734537139817861.f1, SequenceMachineLib.memo_apply] at hle
      have hm1q : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        simp
      rw [hm1q] at hle
      have hq : 5 * (m : ℚ) - 4 ≤ 3 * (k : ℚ) := by linarith
      exact_mod_cast hq
  have hB : ∀ k : ℕ, P565734537139817861.a k = 2 * (k : ℤ) - (SequenceMachineLib.nth (fun j => (k : ℚ) < P565734537139817861.f1 j) 0 : ℤ) := by
    intro k
    simp [P565734537139817861.a]
  have hshift : ∀ k : ℕ, (SequenceMachineLib.nth (fun j => ((k + 5 : ℕ) : ℚ) < P565734537139817861.f1 j) 0 : ℤ) = (SequenceMachineLib.nth (fun j => (k : ℚ) < P565734537139817861.f1 j) 0 : ℤ) + 3 := by
    intro k
    have a1 := hb1 k
    have a2 := hb2 k
    have b1 := hb1 (k + 5)
    have b2 := hb2 (k + 5)
    have e5z : ((k + 5 : ℕ) : ℤ) = (k : ℤ) + 5 := by
      push_cast
      ring
    rw [e5z] at b1 b2
    omega
  have hseed : ∀ k (hk : k < 6), A047381.P14519443007112795214.a k = ([0, 1, 2, 4, 5, 7] : List ℤ)[k]'(by simpa using hk) := by
    intro k hk
    have hlen : k < ([0, 1, 2, 4, 5, 7] : List ℤ).length := by simpa using hk
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 2, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) k hlen
    simpa [A047381.P14519443007112795214.a] using h
  have hr0 : A047381.P14519443007112795214.a 0 = 0 := by simpa using hseed 0 (by decide)
  have hr1 : A047381.P14519443007112795214.a 1 = 1 := by simpa using hseed 1 (by decide)
  have hr2 : A047381.P14519443007112795214.a 2 = 2 := by simpa using hseed 2 (by decide)
  have hr3 : A047381.P14519443007112795214.a 3 = 4 := by simpa using hseed 3 (by decide)
  have hr4 : A047381.P14519443007112795214.a 4 = 5 := by simpa using hseed 4 (by decide)
  have hr5 : A047381.P14519443007112795214.a 5 = 7 := by simpa using hseed 5 (by decide)
  have hstep : ∀ k : ℕ, 6 ≤ k → A047381.P14519443007112795214.a k = A047381.P14519443007112795214.a (k - 1) + A047381.P14519443007112795214.a (k - 5) - A047381.P14519443007112795214.a (k - 6) := by
    intro k hk
    have hlen : ([0, 1, 2, 4, 5, 7] : List ℤ).length ≤ k := by simpa using hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 1, 2, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) k hlen
    have e1 : k - 1 < k := by omega
    have e5 : k - 5 < k := by omega
    have e6 : k - 6 < k := by omega
    simp [e1, e5, e6] at h
    exact h
  have key : ∀ n : ℕ, P565734537139817861.a n = A047381.P14519443007112795214.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n
        · rw [hB 0, hr0]
          have s1 := hb1 0
          have s2 := hb2 0
          omega
        · rw [hB 1, hr1]
          have s1 := hb1 1
          have s2 := hb2 1
          omega
        · rw [hB 2, hr2]
          have s1 := hb1 2
          have s2 := hb2 2
          omega
        · rw [hB 3, hr3]
          have s1 := hb1 3
          have s2 := hb2 3
          omega
        · rw [hB 4, hr4]
          have s1 := hb1 4
          have s2 := hb2 4
          omega
        · rw [hB 5, hr5]
          have s1 := hb1 5
          have s2 := hb2 5
          omega
      · have hn6 : 6 ≤ n := by omega
        rw [hstep n hn6, ← ih (n - 1) (by omega), ← ih (n - 5) (by omega), ← ih (n - 6) (by omega), hB n, hB (n - 1), hB (n - 5), hB (n - 6)]
        have hs1 : (SequenceMachineLib.nth (fun j => (n : ℚ) < P565734537139817861.f1 j) 0 : ℤ) = (SequenceMachineLib.nth (fun j => ((n - 5 : ℕ) : ℚ) < P565734537139817861.f1 j) 0 : ℤ) + 3 := by
          have h := hshift (n - 5)
          rw [show n - 5 + 5 = n by omega] at h
          exact h
        have hs2 : (SequenceMachineLib.nth (fun j => ((n - 1 : ℕ) : ℚ) < P565734537139817861.f1 j) 0 : ℤ) = (SequenceMachineLib.nth (fun j => ((n - 6 : ℕ) : ℚ) < P565734537139817861.f1 j) 0 : ℤ) + 3 := by
          have h := hshift (n - 6)
          rw [show n - 6 + 5 = n - 1 by omega] at h
          exact h
        have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          norm_num
        have e5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by
          rw [Nat.cast_sub (by omega : 5 ≤ n)]
          norm_num
        have e6 : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by
          rw [Nat.cast_sub (by omega : 6 ≤ n)]
          norm_num
        rw [e1, e5, e6]
        omega
  intro n
  rw [key n]
  simp [A047381]
