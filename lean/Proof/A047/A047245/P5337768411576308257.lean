import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-a(n-3)]` with `a(0)=0, a(1)=1, a(2)=2` -/
theorem A047245.P5337768411576308257.correct : A047245.P5337768411576308257.Spec := by
  have hf : ∀ m : ℕ, P5337768411576308257.f1 m =
        ((if m % 6 < 3 then 3 * (m / 6) + m % 6 else 3 * (m / 6) + 3 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 3
      · interval_cases m <;> norm_num [P5337768411576308257.f1, SequenceMachineLib.rec_of_lt]
      · have hm3 : 3 ≤ m := by omega
        have hlt : m - 3 < m := by omega
        have hrec : P5337768411576308257.f1 m = (m : ℤ) - P5337768411576308257.f1 (m - 3) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2] : List ℤ)
            (fun n f1 => (n : ℤ) - f1 (n - 3)) (n := m) (by simp; omega)
          simpa [P5337768411576308257.f1, hlt] using h
        rw [hrec, ih (m - 3) hlt]
        split_ifs <;> push_cast <;> omega
  intro n
  set t := n + 1 + 3 * (n / 3) with ht_def
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hcast : (((n / 3 : ℕ) : ℤ) : ℚ) = ((n / 3 : ℕ) : ℚ) := by norm_cast
    rw [hcast]
    have h1 : (3 : ℚ) * ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) := by
      have h1n : 3 * (n / 3) ≤ n := by omega
      exact_mod_cast h1n
    have h2 : (n : ℚ) < (3 : ℚ) * ((n / 3 : ℕ) : ℚ) + 3 := by
      have h2n : n < 3 * (n / 3 + 1) := by omega
      have h2n' : (n : ℚ) < ((3 * (n / 3 + 1) : ℕ) : ℚ) := by exact_mod_cast h2n
      push_cast at h2n'
      linarith
    constructor <;> linarith
  have hRHS : A047245 (n + 1) = (t : ℤ) := by
    rw [ht_def]
    simp only [A047245, Nat.add_sub_cancel, A047245.P17271376881862961864.a,
      SequenceMachineLib.memo_apply]
    rw [hfloor]
    push_cast
    ring
  have htdiv : t / 6 = n / 3 := by omega
  have htmod : t % 6 = n % 3 + 1 := by omega
  have hPhi_t : (if t % 6 < 3 then 3 * (t / 6) + t % 6 else 3 * (t / 6) + 3) = n + 1 := by
    rw [htdiv, htmod]
    split_ifs <;> omega
  have hp_t : (n : ℤ) < P5337768411576308257.f1 t := by
    rw [hf t, hPhi_t]
    omega
  have hmin : ∀ j : ℕ, j < t → P5337768411576308257.f1 j ≤ (n : ℤ) := by
    intro j hj
    rw [hf j]
    have hnat : (if j % 6 < 3 then 3 * (j / 6) + j % 6 else 3 * (j / 6) + 3) ≤ n := by
      split_ifs <;> omega
    exact_mod_cast hnat
  have hcount : Nat.count (fun j => (n : ℤ) < P5337768411576308257.f1 j) t = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    exact not_lt.mpr (hmin j hj)
  have hnth_t : Nat.nth (fun j => (n : ℤ) < P5337768411576308257.f1 j) 0 = t := by
    rw [← hcount]
    exact Nat.nth_count hp_t
  have ha : P5337768411576308257.a n = t := by
    have h1 : P5337768411576308257.a n =
        Nat.nth (fun j => (n : ℤ) < P5337768411576308257.f1 j) 0 := by
      simp [P5337768411576308257.a, SequenceMachineLib.nth_eq]
    rw [h1, hnth_t]
  rw [hRHS, ha]
