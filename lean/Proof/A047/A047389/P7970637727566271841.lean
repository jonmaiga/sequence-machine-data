import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[lcm(1+n, 3)]-n` -/
theorem A047389.P7970637727566271841.correct : A047389.P7970637727566271841.Spec := by
  have hf1_le : ∀ j, P7970637727566271841.f1 j ≤ 3 * (1 + j) := by
    intro j
    simp only [P7970637727566271841.f1, SequenceMachineLib.memo_apply]
    have hdvd : Nat.lcm (1 + j) 3 ∣ 3 * (1 + j) :=
      Nat.lcm_dvd (dvd_mul_left (1 + j) 3) (dvd_mul_right 3 (1 + j))
    exact Nat.le_of_dvd (by omega) hdvd
  have hf1_div_le : ∀ j, (1 + j) % 3 = 0 → P7970637727566271841.f1 j ≤ 1 + j := by
    intro j hj
    simp only [P7970637727566271841.f1, SequenceMachineLib.memo_apply]
    exact Nat.le_of_dvd (by omega)
      (Nat.lcm_dvd dvd_rfl (Nat.dvd_of_mod_eq_zero hj))
  have hf1_notdiv : ∀ j, (1 + j) % 3 ≠ 0 → P7970637727566271841.f1 j = 3 * (1 + j) := by
    intro j hj
    have hcop : Nat.Coprime (1 + j) 3 := by
      have hprime : Nat.Prime 3 := by norm_num
      have hdvd : Nat.gcd (1 + j) 3 ∣ 3 := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime hprime).mp hdvd with h | h
      · show Nat.gcd (1 + j) 3 = 1
        exact h
      · exfalso
        apply hj
        have hd : 3 ∣ 1 + j := by
          rw [← h]
          exact Nat.gcd_dvd_left _ _
        obtain ⟨k, hk⟩ := hd
        omega
    simp only [P7970637727566271841.f1, SequenceMachineLib.memo_apply]
    rw [Nat.Coprime.lcm_eq_mul hcop]
    ring
  have hrec_iff : ∀ j, (∀ l < j, P7970637727566271841.f1 l < P7970637727566271841.f1 j) ↔
      j % 3 ≠ 2 := by
    intro j
    constructor
    · intro hrec
      by_contra hnot
      have hj2 : j % 3 = 2 := by omega
      have hjge : 2 ≤ j := by omega
      have hlt := hrec (j - 1) (by omega)
      have hprev : P7970637727566271841.f1 (j - 1) = 3 * (1 + (j - 1)) :=
        hf1_notdiv _ (by omega)
      have hcurr_le := hf1_div_le j (by omega)
      rw [hprev] at hlt
      omega
    · intro hj l hl
      have hcurr : P7970637727566271841.f1 j = 3 * (1 + j) :=
        hf1_notdiv j (by omega)
      rw [hcurr]
      have hle := hf1_le l
      omega
  have hcount_formula : ∀ m, Nat.count (fun j => j % 3 ≠ 2) m = m - m / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 3 = 2
      · rw [if_neg (by omega)]
        omega
      · rw [if_pos hm]
        omega
  have hunb : ∀ a, ∃ b, a < b ∧ b % 3 ≠ 2 := by
    intro a
    exact ⟨3 * a + 3, by omega, by omega⟩
  have hinf : {j | j % 3 ≠ 2}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, hmgt, hm⟩ := hunb (B + 1)
    have hm2 : m ∈ {j | j % 3 ≠ 2} := hm
    have hle : m ≤ B := hB hm2
    omega
  have hb0 : A047389.P16483093251833599779.a 0 = 3 := by
    show SequenceMachineLib.rec ([3] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) 0 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hb_step : ∀ n, 1 ≤ n →
      A047389.P16483093251833599779.a n =
        7 * ((n : ℤ) + 1) - A047389.P16483093251833599779.a (n - 1) - 6 := by
    intro n hn
    have hlen : ([3] : List ℤ).length ≤ n := by simpa using hn
    show SequenceMachineLib.rec ([3] : List ℤ)
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) n =
      7 * ((n : ℤ) + 1) - SequenceMachineLib.rec ([3] : List ℤ)
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n - 1) - 6
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show n - 1 < n by omega]
  have hb_formula : ∀ n, A047389.P16483093251833599779.a n =
      2 * (n : ℤ) + 3 * ((n / 2 : ℕ) : ℤ) + 3 := by
    intro n
    induction n with
    | zero =>
      rw [hb0]
      norm_num
    | succ k ih =>
      have hb := hb_step (k + 1) (by omega)
      rw [show k + 1 - 1 = k by omega] at hb
      rw [hb, ih]
      omega
  intro n
  have hfun : (fun j => ∀ l < j, P7970637727566271841.f1 l < P7970637727566271841.f1 j) =
      (fun j => j % 3 ≠ 2) := by
    funext j
    exact propext (hrec_iff j)
  have hpb : (n + n / 2) % 3 ≠ 2 := by omega
  have hcb : Nat.count (fun j => j % 3 ≠ 2) (n + n / 2) = n := by
    rw [hcount_formula]
    omega
  have hnth : Nat.nth (fun j => j % 3 ≠ 2) n = n + n / 2 := by
    have h1 : Nat.nth (fun j => j % 3 ≠ 2)
        (Nat.count (fun j => j % 3 ≠ 2) (n + n / 2)) = n + n / 2 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  simp only [P7970637727566271841.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, hfun, hnth]
  have hcurr : P7970637727566271841.f1 (n + n / 2) = 3 * (1 + (n + n / 2)) :=
    hf1_notdiv _ (by omega)
  rw [hcurr]
  have hRHS : A047389 (n + 1) =
      A047389.P16483093251833599779.a n := by
    simp [A047389]
  rw [hRHS, hb_formula n]
  push_cast
  ring
