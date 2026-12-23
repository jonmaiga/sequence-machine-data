import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047358(n+1)-2]` -/
theorem A047305.P8873837385658307100.correct : A047305.P8873837385658307100.Spec := by
  classical
  have hB0 : A047358.P8198623027972847726.a 0 = 2 := by
    have hlen : 0 < [(2 : ℤ)].length := by decide
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) hlen
    simpa [A047358.P8198623027972847726.a] using h
  have hBstep : ∀ n : ℕ, 1 ≤ n →
      A047358.P8198623027972847726.a n =
        (7 * (n + 1) : ℤ) - A047358.P8198623027972847726.a (n - 1) - 9 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have hlen : [(2 : ℤ)].length ≤ n := by
      show 1 ≤ n
      exact hn
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) hlen
    simpa [A047358.P8198623027972847726.a, hlt] using h
  have hpair : ∀ k : ℕ,
      A047358.P8198623027972847726.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      A047358.P8198623027972847726.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · have h1 := hBstep 1 (by norm_num)
        norm_num [hB0] at h1 ⊢
        exact h1
    | succ k ih =>
      have hfirst : A047358.P8198623027972847726.a (2 * (k + 1)) =
          7 * (((k + 1 : ℕ) : ℤ)) + 2 := by
        have h := hBstep (2 * (k + 1)) (by omega)
        have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [e, ih.2] at h
        rw [h]
        push_cast
        ring
      constructor
      · exact hfirst
      · have h := hBstep (2 * (k + 1) + 1) (by omega)
        have e : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [e, hfirst] at h
        rw [h]
        push_cast
        ring
  have hf1 : ∀ j : ℕ, P8873837385658307100.f1 j =
      A047358.P8198623027972847726.a j - 2 := by
    intro j
    simp [P8873837385658307100.f1, A047358]
  have hpar : ∀ j : ℕ, ∃ k : ℕ, j = 2 * k ∨ j = 2 * k + 1 := by
    intro j
    exact ⟨j / 2, by omega⟩
  have hp : ∀ x : ℕ, (∀ j, P8873837385658307100.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 0 ∧ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [hf1, (hpair (x / 7)).1]
        have hnat : x = 7 * (x / 7) := by omega
        have hnatZ : (x : ℤ) = 7 * (((x / 7 : ℕ) : ℤ)) := by
          exact_mod_cast hnat
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf1, (hpair (x / 7)).2]
        have hnat : x = 7 * (x / 7) + 1 := by omega
        have hnatZ : (x : ℤ) = 7 * (((x / 7 : ℕ) : ℤ)) + 1 := by
          exact_mod_cast hnat
        omega
    · intro h j hj
      obtain ⟨k, rfl | rfl⟩ := hpar j
      · rw [hf1, (hpair k).1] at hj
        have hnat : x = 7 * k := by omega
        exact h.1 (by omega)
      · rw [hf1, (hpair k).2] at hj
        have hnat : x = 7 * k + 1 := by omega
        exact h.2 (by omega)
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P8873837385658307100.f1 j ≠ (x : ℤ)) m =
        m - (m + 6) / 7 - (m + 5) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hm
      · have hm0 : m % 7 ≠ 0 := ((hp m).mp hm).1
        have hm1 : m % 7 ≠ 1 := ((hp m).mp hm).2
        have hlt : m % 7 < 7 := Nat.mod_lt _ (by norm_num)
        have hcases : m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
          omega
        rcases hcases with h | h | h | h | h <;> omega
      · have hm7 : m % 7 = 0 ∨ m % 7 = 1 := by
          by_contra hc
          simp only [not_or] at hc
          exact hm ((hp m).mpr ⟨hc.1, hc.2⟩)
        rcases hm7 with h | h <;> omega
  have hinf : {x : ℕ | ∀ j, P8873837385658307100.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1) + 2, ?_, by omega⟩
    exact (hp _).mpr ⟨by omega, by omega⟩
  have hn_th : ∀ n : ℕ,
      Nat.nth (fun x => ∀ j, P8873837385658307100.f1 j ≠ (x : ℤ)) n =
        7 * (n / 5) + (n % 5) + 2 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P8873837385658307100.f1 j ≠ (x : ℤ)) n)] at hc
    have hm0 := ((hp _).mp hmem).1
    have hm1 := ((hp _).mp hmem).2
    omega
  have hG0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    simp [SequenceMachineLib.ogf_zero]
  have hG1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hG0]
  have hG2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hG0, hG1]
  have hG3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hG0, hG1, hG2]
  have hG4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hG0, hG1, hG2, hG3]
  have hG5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hG0, hG1, hG2, hG3, hG4]
  have hGogf : ∀ n : ℕ,
      SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
        (((7 * (n / 5) + (n % 5) + 2 : ℕ) : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : 6 ≤ n
      · have hlen1 : ([2, 1, 1, 1, 1, 1] : List ℤ).length ≤ n := by
          show 6 ≤ n
          exact hn6
        have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
          show 7 ≤ n + 1
          omega
        have hlag := SequenceMachineLib.ogf_eq_lags
          [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
        have hlag2 :
            SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
              SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
              SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
              SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          rw [hlag]
          simp [Finset.sum_range_succ] <;> ring
        rw [hlag2, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        push_cast
        omega
      · have hnlt : n < 6 := by omega
        interval_cases n <;> norm_num [hG0, hG1, hG2, hG3, hG4, hG5]
  intro n
  have ha_val : (P8873837385658307100.a n : ℤ) =
      (((7 * (n / 5) + (n % 5) + 2 : ℕ) : ℤ)) := by
    simp only [P8873837385658307100.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hRHS : A047305 (n + 1) =
      (((7 * (n / 5) + (n % 5) + 2 : ℕ) : ℤ)) := by
    simp only [A047305, A047305.P12762120673703858608.a, SequenceMachineLib.memo_apply]
    rw [Nat.add_sub_cancel]
    exact hGogf n
  rw [ha_val, hRHS]
