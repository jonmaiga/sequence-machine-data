import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[xor(2, and(1, n))]+n` -/
theorem A047276.P12637645646804087881.correct : A047276.P12637645646804087881.Spec := by
  unfold P12637645646804087881.Spec
  have hf : ∀ j, P12637645646804087881.f1 j = 2 + j % 2 := by
    intro j
    have hland : Nat.land 1 j = j % 2 := by simp
    have hlt : j % 2 < 2 := Nat.mod_lt j (by norm_num)
    by_cases h : j % 2 = 0
    · simp [P12637645646804087881.f1, hland, h]
    · have h1 : j % 2 = 1 := by omega
      simp [P12637645646804087881.f1, hland, h, h1]
  have ha_eq : ∀ k, P12637645646804087881.a k =
      ∑ j ∈ Finset.range (k + 1), P12637645646804087881.f1 j + k := by
    intro k
    simp [P12637645646804087881.a]
  have hAstep : ∀ n, 1 ≤ n → P12637645646804087881.a n =
      P12637645646804087881.a (n - 1) + P12637645646804087881.f1 n + 1 := by
    intro n hn
    have e1 : n - 1 + 1 = n := by omega
    rw [ha_eq n, ha_eq (n - 1), e1, Finset.sum_range_succ]
    omega
  have hA0 : P12637645646804087881.a 0 = 2 := by
    rw [ha_eq 0]
    norm_num [Finset.sum_range_succ, hf]
  have hA1 : P12637645646804087881.a 1 = 6 := by
    rw [ha_eq 1]
    norm_num [Finset.sum_range_succ, hf]
  have hQ : ∀ n, 1 ≤ n → (P12637645646804087881.a n : ℤ) +
      (P12637645646804087881.a (n - 1) : ℤ) = 7 * (n : ℤ) + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn
      by_cases h1 : n = 1
      · subst h1
        simp [hA1, hA0]
      · have hn2 : 2 ≤ n := by omega
        have IH' := IH (n - 1) (by omega) (by omega)
        have hstepn := hAstep n (by omega)
        have hstepnm1 := hAstep (n - 1) (by omega)
        have h1int : (P12637645646804087881.a n : ℤ) =
            (P12637645646804087881.a (n - 1) : ℤ) +
            (P12637645646804087881.f1 n : ℤ) + 1 := by
          exact_mod_cast hstepn
        have h2int : (P12637645646804087881.a (n - 1) : ℤ) =
            (P12637645646804087881.a (n - 1 - 1) : ℤ) +
            (P12637645646804087881.f1 (n - 1) : ℤ) + 1 := by
          exact_mod_cast hstepnm1
        have hfnint : (P12637645646804087881.f1 n : ℤ) =
            2 + ((n % 2 : ℕ) : ℤ) := by
          rw [hf n]
          push_cast
          ring
        have hfprevint : (P12637645646804087881.f1 (n - 1) : ℤ) =
            2 + (((n - 1) % 2 : ℕ) : ℤ) := by
          rw [hf (n - 1)]
          push_cast
          ring
        have hmodnat : n % 2 + (n - 1) % 2 = 1 := by omega
        have hmodint : ((n % 2 : ℕ) : ℤ) + (((n - 1) % 2 : ℕ) : ℤ) = 1 := by
          exact_mod_cast hmodnat
        omega
  have hB0 : A047276.P16660168488954150378.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by simp)
    simp only [A047276.P16660168488954150378.a]
    rw [h]
    simp
  have hBstep : ∀ n, 1 ≤ n → A047276.P16660168488954150378.a n =
      (7 * (n + 1) : ℤ) - A047276.P16660168488954150378.a (n - 1) - 6 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simp only [A047276.P16660168488954150378.a]
    rw [h]
    simp [hlt]
  have hmain : ∀ n, (P12637645646804087881.a n : ℤ) =
      A047276.P16660168488954150378.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [hA0, hB0]
      · have hn : 1 ≤ n := by omega
        have IH' := IH (n - 1) (by omega)
        have hB := hBstep n hn
        have hQn := hQ n hn
        rw [hB]
        omega
  intro n
  rw [hmain n]
  simp [A047276]
