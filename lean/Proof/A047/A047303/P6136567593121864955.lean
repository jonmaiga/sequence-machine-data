import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n/gcd(7, n+2)]` -/
theorem A047303.P6136567593121864955.correct : A047303.P6136567593121864955.Spec := by
  have hf1_not : ∀ j, j % 7 ≠ 5 → P6136567593121864955.f1 j = (j : ℚ) := by
    intro j hj
    have hgcd : Nat.gcd 7 (j + 2) = 1 := by
      rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 7 (j + 2)) with h | h
      · exact h
      · exfalso
        have hdvd : 7 ∣ j + 2 := by
          rw [← h]
          exact Nat.gcd_dvd_right 7 (j + 2)
        omega
    simp only [P6136567593121864955.f1, SequenceMachineLib.memo_apply, hgcd]
    norm_num
  have hf1_five : ∀ j, j % 7 = 5 → P6136567593121864955.f1 j = (j : ℚ) / 7 := by
    intro j hj
    have hgcd : Nat.gcd 7 (j + 2) = 7 := by
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left 7 (j + 2)
      · apply Nat.dvd_gcd
        · exact dvd_refl 7
        · omega
    simp only [P6136567593121864955.f1, SequenceMachineLib.memo_apply, hgcd]
    norm_num
  have hrec_iff : ∀ j, (∀ l < j, P6136567593121864955.f1 l < P6136567593121864955.f1 j) ↔ j % 7 ≠ 5 := by
    intro j
    constructor
    · intro hjrec
      by_contra hnot
      have hj5 : j % 7 = 5 := by omega
      have hjge : 5 ≤ j := by omega
      have hlt := hjrec (j - 1) (by omega)
      rw [hf1_not (j - 1) (by omega), hf1_five j hj5] at hlt
      have hcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      rw [hcast] at hlt
      have hjq : (5 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hjge
      linarith
    · intro hj l hl
      rw [hf1_not j hj]
      have hle : P6136567593121864955.f1 l ≤ (l : ℚ) := by
        by_cases hl5 : l % 7 = 5
        · rw [hf1_five l hl5]
          have hl0 : (0 : ℚ) ≤ (l : ℚ) := by exact_mod_cast Nat.zero_le l
          linarith
        · rw [hf1_not l hl5]
      have hltq : (l : ℚ) < (j : ℚ) := by exact_mod_cast hl
      linarith
  have hcount_formula : ∀ m, Nat.count (fun j => j % 7 ≠ 5) m = m - (m + 1) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif <;> omega
  have hp_b : ∀ n, (n + (n + 1) / 6) % 7 ≠ 5 := by
    intro n
    omega
  have hcount_b : ∀ n, Nat.count (fun j => j % 7 ≠ 5) (n + (n + 1) / 6) = n := by
    intro n
    rw [hcount_formula]
    omega
  have hunb_gt : ∀ a, ∃ b, a < b ∧ b % 7 ≠ 5 := by
    intro a
    by_cases ha : a % 7 = 5
    · exact ⟨a + 8, by omega, by omega⟩
    · exact ⟨a + 7, by omega, by omega⟩
  have hunb : ∀ a, ∃ b, a ≤ b ∧ b % 7 ≠ 5 := by
    intro a
    obtain ⟨b, hb1, hb2⟩ := hunb_gt a
    exact ⟨b, by omega, hb2⟩
  have hinf : {j | j % 7 ≠ 5}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, hm1, hm2⟩ := hunb (B + 1)
    have hle : m ≤ B := hB hm2
    omega
  have hnth_b : ∀ n, Nat.nth (fun j => j % 7 ≠ 5) n = n + (n + 1) / 6 := by
    intro n
    have hpb : (n + (n + 1) / 6) % 7 ≠ 5 := hp_b n
    have h1 : Nat.nth (fun j => j % 7 ≠ 5) (Nat.count (fun j => j % 7 ≠ 5) (n + (n + 1) / 6)) = n + (n + 1) / 6 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount_b n] at h1
    exact h1
  have hrecA : ∀ n, P14416991591289247689.a n = ((n + (n + 1) / 6 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 7
      · have hseed : P14416991591289247689.a n =
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)[n]'(by simpa using hn) := by
          simp only [P14416991591289247689.a]
          exact SequenceMachineLib.rec_of_lt _ _ hn
        rw [hseed]
        interval_cases n <;> norm_num
      · have hn7 : 7 ≤ n := by omega
        have hstep : P14416991591289247689.a n = P14416991591289247689.a (n - 1) + P14416991591289247689.a (n - 6) - P14416991591289247689.a (n - 7) := by
          have hle := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) hn7
          simp only [P14416991591289247689.a]
          rw [hle]
          simp [show n - 1 < n by omega, show n - 6 < n by omega, show n - 7 < n by omega]
        rw [hstep, ih (n - 1) (by omega), ih (n - 6) (by omega), ih (n - 7) (by omega)]
        have hnat : (n - 1) + ((n - 1) + 1) / 6 + ((n - 6) + ((n - 6) + 1) / 6) = (n + (n + 1) / 6) + ((n - 7) + ((n - 7) + 1) / 6) := by omega
        have hcast : (((n - 1) + ((n - 1) + 1) / 6 : ℕ) : ℤ) + (((n - 6) + ((n - 6) + 1) / 6 : ℕ) : ℤ) = ((n + (n + 1) / 6 : ℕ) : ℤ) + (((n - 7) + ((n - 7) + 1) / 6 : ℕ) : ℤ) := by exact_mod_cast hnat
        linarith [hcast]
  intro n
  have hfun : (fun j => ∀ l < j, P6136567593121864955.f1 l < P6136567593121864955.f1 j) = (fun j => j % 7 ≠ 5) := by
    funext j
    exact propext (hrec_iff j)
  simp only [P6136567593121864955.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_b]
  rw [hf1_not _ (hp_b n)]
  simp only [A047303, Nat.add_sub_cancel]
  rw [hrecA n]
  norm_cast
