import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*or(1, n)+n-1]+floor(n/4)` -/
theorem A047365.P692173435028565759.correct : A047365.P692173435028565759.Spec := by
  classical
    have hlor0 : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
      intro k
      apply Nat.eq_of_testBit_eq
      intro i
      show ((1 : ℕ) ||| 2 * k).testBit i = (2 * k + 1).testBit i
      rw [Nat.testBit_lor]
      cases i with
      | zero =>
        have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
        simp [hodd]
      | succ i =>
        have e1 : (2 * k) / 2 = k := by omega
        have e2 : (2 * k + 1) / 2 = k := by omega
        have e0 : (1 : ℕ) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, e1, e2, e0]
        simp
    have hlor1 : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
      intro k
      apply Nat.eq_of_testBit_eq
      intro i
      show ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
      rw [Nat.testBit_lor]
      cases i with
      | zero =>
        have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
        simp [hodd]
      | succ i =>
        have e1 : (2 * k + 1) / 2 = k := by omega
        have e0 : (1 : ℕ) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, e1, e0]
        simp
    have hf_even : ∀ k : ℕ, P692173435028565759.f1 (2 * k) = 6 * (k : ℤ) + 1 := by
      intro k
      simp only [P692173435028565759.f1, SequenceMachineLib.memo_apply]
      rw [hlor0 k]
      push_cast
      ring
    have hf_odd : ∀ k : ℕ, P692173435028565759.f1 (2 * k + 1) = 6 * (k : ℤ) + 2 := by
      intro k
      simp only [P692173435028565759.f1, SequenceMachineLib.memo_apply]
      rw [hlor1 k]
      push_cast
      ring
    have hp : ∀ x : ℕ, (∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 2 := by
      intro x
      constructor
      · intro h
        constructor
        · intro hx
          apply h (2 * (x / 6))
          rw [hf_even]
          have hdm : x = 6 * (x / 6) + 1 := by omega
          omega
        · intro hx
          apply h (2 * (x / 6) + 1)
          rw [hf_odd]
          have hdm : x = 6 * (x / 6) + 2 := by omega
          omega
      · intro h j hj
        obtain ⟨k, hk | hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
        · rw [hk, hf_even] at hj
          omega
        · rw [hk, hf_odd] at hj
          omega
    have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) m =
        4 * (m / 6) + min (m % 6) 1 + min ((m % 6) - 3) 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.count_succ, ih]
        by_cases hm : ∀ j, P692173435028565759.f1 j ≠ (m : ℤ)
        · rw [if_pos hm]
          obtain ⟨hm1, hm2⟩ := (hp m).mp hm
          have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
          rcases hr with hr | hr | hr | hr | hr | hr <;> omega
        · rw [if_neg hm]
          have hm6 : m % 6 = 1 ∨ m % 6 = 2 := by
            by_contra hne
            push_neg at hne
            exact hm ((hp m).mpr hne)
          have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
          rcases hr with hr | hr | hr | hr | hr | hr <;> omega
    have hinf : {x : ℕ | ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)}.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro a
      refine ⟨6 * (a + 1), ?_, by omega⟩
      simp only [Set.mem_setOf_eq]
      apply (hp _).mpr
      constructor <;> omega
    have hy : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) n =
        6 * (n / 4) + (n % 4) + (if n % 4 = 0 then 0 else 2) := by
      intro n
      have hmem := Nat.nth_mem_of_infinite hinf n
      obtain ⟨hm1, hm2⟩ := (hp _).mp hmem
      have hc := Nat.count_nth_of_infinite hinf n
      rw [hcount] at hc
      have h6 : (Nat.nth (fun x => ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) n) % 6 = 0 ∨
          (Nat.nth (fun x => ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) n) % 6 = 3 ∨
          (Nat.nth (fun x => ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) n) % 6 = 4 ∨
          (Nat.nth (fun x => ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) n) % 6 = 5 := by omega
      have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h6 with h6 | h6 | h6 | h6 <;> rcases h4 with h4 | h4 | h4 | h4 <;>
        rw [h6] at hc <;> split_ifs <;> omega
    have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
      intro n
      rw [Int.floor_eq_iff]
      have h1 : (n / 4) * 4 ≤ n := by omega
      have h2 : n < (n / 4 + 1) * 4 := by omega
      have h1Q : (((n / 4) * 4 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      have h2Q : (n : ℚ) < (((n / 4 + 1) * 4 : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h1Q h2Q
      simp only [Int.cast_natCast]
      constructor <;> linarith
    have hB : ∀ n : ℕ, A047365.P9698596822571819951.a n =
        7 * ((n / 4 : ℕ) : ℤ) + ((n % 4 : ℕ) : ℤ) + (if n % 4 = 0 then 0 else 2) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n < 5
        · interval_cases n <;> norm_num [A047365.P9698596822571819951.a, SequenceMachineLib.rec_of_lt]
        · have hn5 : 5 ≤ n := by omega
          have hstep : A047365.P9698596822571819951.a n =
              A047365.P9698596822571819951.a (n - 1) + A047365.P9698596822571819951.a (n - 4) -
                A047365.P9698596822571819951.a (n - 5) := by
            have hrec := SequenceMachineLib.rec_of_le ([0, 3, 4, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hn5
            dsimp only at hrec
            rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
              if_pos (show n - 5 < n by omega)] at hrec
            exact hrec
          rw [hstep, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
          have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
          rcases hr with hr | hr | hr | hr <;> split_ifs <;> omega
    intro n
    have ha : P692173435028565759.a n =
        ((Nat.nth (fun x => ∀ j, P692173435028565759.f1 j ≠ (x : ℤ)) n : ℤ) + ⌊(n : ℚ) / 4⌋) := by
      simp only [P692173435028565759.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    have htarget : A047365 (n + 1) = A047365.P9698596822571819951.a n := by
      simp [A047365]
    rw [ha, hy n, hfloor n, htarget, hB n]
    by_cases h4 : n % 4 = 0 <;> simp [h4] <;> push_cast <;> ring
