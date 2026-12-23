import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2*gcd(3, n)-1]-2` -/
theorem A047364.P696324565169731672.correct : A047364.P696324565169731672.Spec := by
  intro n
  have hf : ∀ j : ℕ, P696324565169731672.f1 j = (2 * Nat.gcd 3 j : ℤ) - 1 := by
    intro j
    simp [P696324565169731672.f1]
  have ha_eq : ∀ j : ℕ, P696324565169731672.a j =
      (∑ k ∈ Finset.range (j + 1), P696324565169731672.f1 k) - 2 := by
    intro j
    simp [P696324565169731672.a]
  have hgcd : ∀ m : ℕ, 3 ≤ m → Nat.gcd 3 m = Nat.gcd 3 (m - 3) := by
    intro m hm
    have e1 : Nat.gcd 3 m = Nat.gcd (m % 3) 3 := Nat.gcd_rec 3 m
    have e2 : Nat.gcd 3 (m - 3) = Nat.gcd ((m - 3) % 3) 3 := Nat.gcd_rec 3 (m - 3)
    rw [e1, e2]
    have hmod : m % 3 = (m - 3) % 3 := by omega
    rw [hmod]
  have hstepL : ∀ m : ℕ, 1 ≤ m → P696324565169731672.a m =
      P696324565169731672.a (m - 1) + P696324565169731672.f1 m := by
    intro m hm
    rw [ha_eq m, ha_eq (m - 1)]
    have e : m - 1 + 1 = m := by omega
    rw [e, Finset.sum_range_succ]
    ring
  have hb0 : A047364.P6091633767157942556.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047364.P6091633767157942556.a] using h
  have hb1 : A047364.P6091633767157942556.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047364.P6091633767157942556.a] using h
  have hb2 : A047364.P6091633767157942556.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047364.P6091633767157942556.a] using h
  have hb3 : A047364.P6091633767157942556.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047364.P6091633767157942556.a] using h
  have hb_step : ∀ m : ℕ, 4 ≤ m → A047364.P6091633767157942556.a m =
      A047364.P6091633767157942556.a (m - 1) + A047364.P6091633767157942556.a (m - 3) -
        A047364.P6091633767157942556.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simp; omega)
    simpa [A047364.P6091633767157942556.a, show m - 1 < m by omega,
      show m - 3 < m by omega, show m - 4 < m by omega] using h
  have hb_eq : ∀ m : ℕ, A047364 (m + 1) =
      A047364.P6091633767157942556.a m := by
    intro m
    simp [A047364]
  have ha0 : P696324565169731672.a 0 = 3 := by
    norm_num [ha_eq, hf, Finset.sum_range_succ]
  have ha1 : P696324565169731672.a 1 = 4 := by
    norm_num [ha_eq, hf, Finset.sum_range_succ]
  have ha2 : P696324565169731672.a 2 = 5 := by
    norm_num [ha_eq, hf, Finset.sum_range_succ]
  have ha3 : P696324565169731672.a 3 = 10 := by
    norm_num [ha_eq, hf, Finset.sum_range_succ]
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hn : n < 4
  · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb_eq, hb0, hb1, hb2, hb3]
  · have hn4 : 4 ≤ n := by omega
    have ih1 := ih (n - 1) (by omega)
    have ih3 := ih (n - 3) (by omega)
    have ih4 := ih (n - 4) (by omega)
    rw [hb_eq (n - 1)] at ih1
    rw [hb_eq (n - 3)] at ih3
    rw [hb_eq (n - 4)] at ih4
    have hLn := hstepL n (by omega)
    have hL3 := hstepL (n - 3) (by omega)
    have e43 : n - 3 - 1 = n - 4 := by omega
    rw [e43] at hL3
    have hfper : P696324565169731672.f1 n = P696324565169731672.f1 (n - 3) := by
      rw [hf n, hf (n - 3), hgcd n (by omega)]
    rw [hb_eq n, hb_step n hn4, ← ih1,← ih3, ← ih4]
    omega
