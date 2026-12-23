import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(a(n-1))*a(n-4)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4, a(4)=1` -/
theorem A047279.P12951503544040208780.correct : A047279.P12951503544040208780.Spec := by
  have hf0 : P12951503544040208780.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 4, 1] (fun n f1 => f1 (f1 (n - 1)) * f1 (n - 4)) (n := 0) (by decide)
    simpa [P12951503544040208780.f1] using h
  have hf1 : P12951503544040208780.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 4, 1] (fun n f1 => f1 (f1 (n - 1)) * f1 (n - 4)) (n := 1) (by decide)
    simpa [P12951503544040208780.f1] using h
  have hf2 : P12951503544040208780.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 4, 1] (fun n f1 => f1 (f1 (n - 1)) * f1 (n - 4)) (n := 2) (by decide)
    simpa [P12951503544040208780.f1] using h
  have hf3 : P12951503544040208780.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 4, 1] (fun n f1 => f1 (f1 (n - 1)) * f1 (n - 4)) (n := 3) (by decide)
    simpa [P12951503544040208780.f1] using h
  have hf4 : P12951503544040208780.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 4, 1] (fun n f1 => f1 (f1 (n - 1)) * f1 (n - 4)) (n := 4) (by decide)
    simpa [P12951503544040208780.f1] using h
  have hb0 : P18291416891113894150.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P18291416891113894150.a] using h
  have hb1 : P18291416891113894150.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P18291416891113894150.a] using h
  have hb2 : P18291416891113894150.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P18291416891113894150.a] using h
  have hb3 : P18291416891113894150.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P18291416891113894150.a] using h
  have hb4 : P18291416891113894150.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 2, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P18291416891113894150.a] using h
  have hb_rec : ∀ n, 5 ≤ n → P18291416891113894150.a n = P18291416891113894150.a (n - 1) + P18291416891113894150.a (n - 4) - P18291416891113894150.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 2, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [P18291416891113894150.a, h1, h4, h5] using h
  have hf_rec_of_bound : ∀ n, 5 ≤ n → P12951503544040208780.f1 (n - 1) < n → P12951503544040208780.f1 n = P12951503544040208780.f1 (P12951503544040208780.f1 (n - 1)) * P12951503544040208780.f1 (n - 4) := by
    intro n hn hb
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 4, 1] (fun n f1 => f1 (f1 (n - 1)) * f1 (n - 4)) (n := n) (by simpa using hn)
    dsimp only at h
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have hb' : SequenceMachineLib.rec [0, 1, 1, 4, 1] (fun n f1 => f1 (f1 (n - 1)) * f1 (n - 4)) (n - 1) < n := hb
    rw [if_pos h1, if_pos hb', if_pos h4] at h
    simpa only [P12951503544040208780.f1] using h
  have hf_formula : ∀ n, P12951503544040208780.f1 n = if n = 0 then 0 else if n % 4 = 3 then 4 else 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn5 : n < 5
    · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3, hf4]
    · have hn : 5 ≤ n := by omega
      have ih4 := IH (n - 4) (by omega)
      have ih1 := IH (n - 1) (by omega)
      have hle : P12951503544040208780.f1 (n - 1) ≤ 4 := by
        rw [ih1]
        split_ifs <;> norm_num
      have hbound : P12951503544040208780.f1 (n - 1) < n := by omega
      have hrecn : P12951503544040208780.f1 n = P12951503544040208780.f1 (P12951503544040208780.f1 (n - 1)) * P12951503544040208780.f1 (n - 4) := hf_rec_of_bound n hn hbound
      have hff1 : P12951503544040208780.f1 (P12951503544040208780.f1 (n - 1)) = 1 := by
        have hm0 : n - 1 ≠ 0 := by omega
        by_cases hm : (n - 1) % 4 = 3
        · have hv : P12951503544040208780.f1 (n - 1) = 4 := by
            rw [ih1]
            simp [hm0, hm]
          rw [hv]
          exact hf4
        · have hv : P12951503544040208780.f1 (n - 1) = 1 := by
            rw [ih1]
            simp [hm0, hm]
          rw [hv]
          exact hf1
      rw [hrecn, hff1, ih4]
      have hn0 : n ≠ 0 := by omega
      have hn40 : n - 4 ≠ 0 := by omega
      have hmod : n % 4 = (n - 4) % 4 := by omega
      simp [hn0, hn40, hmod]
  have hf_rec : ∀ n, 5 ≤ n → P12951503544040208780.f1 n = P12951503544040208780.f1 (P12951503544040208780.f1 (n - 1)) * P12951503544040208780.f1 (n - 4) := by
    intro n hn
    have hle : P12951503544040208780.f1 (n - 1) ≤ 4 := by
      rw [hf_formula (n - 1)]
      split_ifs <;> norm_num
    have hbound : P12951503544040208780.f1 (n - 1) < n := by omega
    exact hf_rec_of_bound n hn hbound
  have hff : ∀ m, 1 ≤ m → P12951503544040208780.f1 (P12951503544040208780.f1 m) = 1 := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    rw [hf_formula m]
    by_cases hmmod : m % 4 = 3
    · simp [hm0, hmmod, hf4]
    · simp [hm0, hmmod, hf1]
  have hb_diff : ∀ n, P18291416891113894150.a n - P18291416891113894150.a (n - 1) = (P12951503544040208780.f1 n : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn5 : n < 5
    · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4, hf0, hf1, hf2, hf3, hf4]
    · have hn : 5 ≤ n := by omega
      have ih4 := IH (n - 4) (by omega)
      have e : (n - 4) - 1 = n - 5 := by omega
      rw [e] at ih4
      have hfn : P12951503544040208780.f1 n = P12951503544040208780.f1 (n - 4) := by
        rw [hf_rec n hn, hff (n - 1) (by omega), one_mul]
      calc P18291416891113894150.a n - P18291416891113894150.a (n - 1) = P18291416891113894150.a (n - 4) - P18291416891113894150.a (n - 5) := by
            rw [hb_rec n hn]
            ring
        _ = (P12951503544040208780.f1 (n - 4) : ℤ) := ih4
        _ = (P12951503544040208780.f1 n : ℤ) := by rw [hfn]
  have hsum_b : ∀ n, (↑(∑ j ∈ Finset.range (n + 1), P12951503544040208780.f1 j) : ℤ) = P18291416891113894150.a n := by
    intro n
    induction n with
    | zero => simp [hf0, hb0]
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ih]
      have hd := hb_diff (m + 1)
      simp only [Nat.add_sub_cancel] at hd
      linarith
  intro n
  have h := hsum_b n
  simpa only [P12951503544040208780.a, A047279, SequenceMachineLib.memo_apply, Nat.add_sub_cancel] using h
