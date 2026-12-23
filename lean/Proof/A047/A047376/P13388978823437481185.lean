import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, comp[4*n])+n` -/
theorem A047376.P13388978823437481185.correct : A047376.P13388978823437481185.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hf1 : ∀ j : ℕ, P13388978823437481185.f1 j = 4 * j := by
    intro j
    simp only [P13388978823437481185.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P13388978823437481185.f1 j ≠ x) ↔ x % 4 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 4)
      rw [hf1]
      omega
    · intro hx j
      rw [hf1]
      omega
  have ha_eq : ∀ k : ℕ, P13388978823437481185.a k =
      Nat.lor 1 (Nat.nth (fun x => ∀ j, P13388978823437481185.f1 j ≠ x) k) + k := by
    intro k
    simp only [P13388978823437481185.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P13388978823437481185.f1 j ≠ x) m = m - (m + 3) / 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 0
      · have hpm : ¬ ∀ j, P13388978823437481185.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P13388978823437481185.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hnth : ∀ k : ℕ, Nat.nth (fun x => ∀ j, P13388978823437481185.f1 j ≠ x) k =
      k + 1 + k / 3 := by
    intro k
    have hpC : ∀ j, P13388978823437481185.f1 j ≠ (k + 1 + k / 3) :=
      (hp_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P13388978823437481185.f1 j ≠ x)
        (k + 1 + k / 3) = k := by
      rw [hcount]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P13388978823437481185.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hb_step : ∀ k : ℕ, 4 ≤ k → P16363263419380333710.a k =
      P16363263419380333710.a (k - 1) + P16363263419380333710.a (k - 3) -
      P16363263419380333710.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hk
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simp only [P16363263419380333710.a]
    rw [h]
    simp [h1, h3, h4]
  have hb0 : P16363263419380333710.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P16363263419380333710.a] using h
  have hb1 : P16363263419380333710.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P16363263419380333710.a] using h
  have hb2 : P16363263419380333710.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P16363263419380333710.a] using h
  have hb3 : P16363263419380333710.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P16363263419380333710.a] using h
  have hF : ∀ k : ℕ, 4 ≤ k → (7 * ((k / 3 : ℕ) : ℤ) + (if k % 3 = 0 then (1 : ℤ) else if k % 3 = 1 then (4 : ℤ) else (5 : ℤ))) = (7 * (((k - 1) / 3 : ℕ) : ℤ) + (if (k - 1) % 3 = 0 then (1 : ℤ) else if (k - 1) % 3 = 1 then (4 : ℤ) else (5 : ℤ))) + (7 * (((k - 3) / 3 : ℕ) : ℤ) + (if (k - 3) % 3 = 0 then (1 : ℤ) else if (k - 3) % 3 = 1 then (4 : ℤ) else (5 : ℤ))) - (7 * (((k - 4) / 3 : ℕ) : ℤ) + (if (k - 4) % 3 = 0 then (1 : ℤ) else if (k - 4) % 3 = 1 then (4 : ℤ) else (5 : ℤ))) := by
    intro k hk
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have e1 : (k - 1) % 3 = 2 := by omega
      have e3 : (k - 3) % 3 = 0 := by omega
      have e4 : (k - 4) % 3 = 2 := by omega
      have d1 : (k - 1) / 3 = k / 3 - 1 := by omega
      have d3 : (k - 3) / 3 = k / 3 - 1 := by omega
      have d4 : (k - 4) / 3 = k / 3 - 2 := by omega
      rw [d1, d3, d4]
      simp [hr, e1, e3, e4]; omega
    · have e1 : (k - 1) % 3 = 0 := by omega
      have e3 : (k - 3) % 3 = 1 := by omega
      have e4 : (k - 4) % 3 = 0 := by omega
      have d1 : (k - 1) / 3 = k / 3 := by omega
      have d3 : (k - 3) / 3 = k / 3 - 1 := by omega
      have d4 : (k - 4) / 3 = k / 3 - 1 := by omega
      rw [d1, d3, d4]
      simp [hr, e1, e3, e4]; omega
    · have e1 : (k - 1) % 3 = 1 := by omega
      have e3 : (k - 3) % 3 = 2 := by omega
      have e4 : (k - 4) % 3 = 1 := by omega
      have d1 : (k - 1) / 3 = k / 3 := by omega
      have d3 : (k - 3) / 3 = k / 3 - 1 := by omega
      have d4 : (k - 4) / 3 = k / 3 - 1 := by omega
      rw [d1, d3, d4]
      simp [hr, e1, e3, e4]; omega
  have haF : ∀ k : ℕ, (P13388978823437481185.a k : ℤ) =
      (7 * ((k / 3 : ℕ) : ℤ) + (if k % 3 = 0 then (1 : ℤ) else if k % 3 = 1 then (4 : ℤ) else (5 : ℤ))) := by
    intro k
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have hj : (k + 1 + k / 3) % 2 = 1 := by omega
      rw [ha_eq k, hnth k, hlor, hj]
      simp [hr]; omega
    · have hj : (k + 1 + k / 3) % 2 = 0 := by omega
      rw [ha_eq k, hnth k, hlor, hj]
      simp [hr]; omega
    · have hj : (k + 1 + k / 3) % 2 = 1 := by omega
      rw [ha_eq k, hnth k, hlor, hj]
      simp [hr]; omega
  have hbF : ∀ k : ℕ, P16363263419380333710.a k =
      (7 * ((k / 3 : ℕ) : ℤ) + (if k % 3 = 0 then (1 : ℤ) else if k % 3 = 1 then (4 : ℤ) else (5 : ℤ))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hkcases with rfl | rfl | rfl | rfl
        · rw [hb0]; norm_num
        · rw [hb1]; norm_num
        · rw [hb2]; norm_num
        · rw [hb3]; norm_num
      · have hk4 : 4 ≤ k := by omega
        rw [hb_step k hk4, IH (k - 1) (by omega), IH (k - 3) (by omega),
          IH (k - 4) (by omega)]
        exact (hF k hk4).symm
  have hrhs : A047376 (n + 1) = P16363263419380333710.a n := rfl
  rw [hrhs, haF n, hbF n]
