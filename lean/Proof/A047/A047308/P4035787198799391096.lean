import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=1, a(4)=1, a(5)=1` -/
theorem A047308.P4035787198799391096.correct : A047308.P4035787198799391096.Spec := by
  intro n
  have hf0 : P4035787198799391096.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P4035787198799391096.f1] using h
  have hf1 : P4035787198799391096.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P4035787198799391096.f1] using h
  have hf2 : P4035787198799391096.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P4035787198799391096.f1] using h
  have hf3 : P4035787198799391096.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P4035787198799391096.f1] using h
  have hf4 : P4035787198799391096.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P4035787198799391096.f1] using h
  have hf5 : P4035787198799391096.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P4035787198799391096.f1] using h
  have hf_rec : ∀ n, 6 ≤ n →
      P4035787198799391096.f1 n =
        P4035787198799391096.f1 (n - 5) ^ P4035787198799391096.f1 (n - 1) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 3, 1, 1, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := n) (by simpa using hn)
    have h5 : n - 5 < n := by omega
    have h1 : n - 1 < n := by omega
    simpa [P4035787198799391096.f1, h5, h1] using h
  have hf_formula : ∀ n, n ≠ 0 →
      P4035787198799391096.f1 n = if n % 5 = 1 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro hn
    by_cases hn6 : n < 6
    · have hn1 : 1 ≤ n := by omega
      interval_cases n <;> simp [hf1, hf2, hf3, hf4, hf5]
    · have hn6' : 6 ≤ n := by omega
      have hrec := hf_rec n hn6'
      have ih5 := ih (n - 5) (by omega) (by omega)
      have ih1 := ih (n - 1) (by omega) (by omega)
      rw [hrec, ih5, ih1]
      by_cases hm : n % 5 = 1
      · have hm5 : (n - 5) % 5 = 1 := by omega
        have hm1 : (n - 1) % 5 ≠ 1 := by omega
        simp [hm, hm5, hm1]
      · have hm5 : (n - 5) % 5 ≠ 1 := by omega
        simp [hm, hm5]
  have hblock : ∀ m,
      P4035787198799391096.f1 (m + 1) + P4035787198799391096.f1 (m + 2) +
        P4035787198799391096.f1 (m + 3) + P4035787198799391096.f1 (m + 4) +
        P4035787198799391096.f1 (m + 5) = 7 := by
    intro m
    rw [hf_formula (m + 1) (by omega), hf_formula (m + 2) (by omega),
      hf_formula (m + 3) (by omega), hf_formula (m + 4) (by omega),
      hf_formula (m + 5) (by omega)]
    have e1 : (m + 1) % 5 = 1 ↔ m % 5 = 0 := by omega
    have e2 : (m + 2) % 5 = 1 ↔ m % 5 = 4 := by omega
    have e3 : (m + 3) % 5 = 1 ↔ m % 5 = 3 := by omega
    have e4 : (m + 4) % 5 = 1 ↔ m % 5 = 2 := by omega
    have e5 : (m + 5) % 5 = 1 ↔ m % 5 = 1 := by omega
    have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
      have hlt := Nat.mod_lt m (show 0 < 5 by norm_num)
      omega
    rcases hm with h | h | h | h | h <;>
      norm_num [e1, e2, e3, e4, e5, h]
  have hsum : ∀ n,
      ((∑ j ∈ Finset.range (n + 1), P4035787198799391096.f1 j) : ℤ) =
        (n : ℤ) + 2 * ⌈(n : ℚ) / 5⌉ := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn5 : n < 5
    · interval_cases n <;>
        norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have ih_m := ih m (by omega)
      have hsum_m5 :
          ((∑ j ∈ Finset.range (m + 5 + 1), P4035787198799391096.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range (m + 1), P4035787198799391096.f1 j) : ℤ) + 7 := by
        have hb : (P4035787198799391096.f1 (m + 1) : ℤ) +
            (P4035787198799391096.f1 (m + 2) : ℤ) +
            (P4035787198799391096.f1 (m + 3) : ℤ) +
            (P4035787198799391096.f1 (m + 4) : ℤ) +
            (P4035787198799391096.f1 (m + 5) : ℤ) = 7 := by
          exact_mod_cast hblock m
        simp only [Finset.sum_range_succ]
        linarith [hb]
      rw [hsum_m5, ih_m]
      have hceil : ⌈(((m + 5 : ℕ) : ℚ)) / 5⌉ = ⌈(m : ℚ) / 5⌉ + 1 := by
        have heq : (((m + 5 : ℕ) : ℚ)) / 5 = (m : ℚ) / 5 + 1 := by
          push_cast
          ring
        rw [heq, Int.ceil_add_one]
      rw [hceil]
      push_cast
      ring
  simp only [P4035787198799391096.a, A047308,
    A047308.P17500574212671478449.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  push_cast
  rw [hsum n]
  ring
