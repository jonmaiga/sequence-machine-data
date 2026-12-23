import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n+n²%7]` -/
theorem A047343.P15567531615017842964.correct : A047343.P15567531615017842964.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, A047343.P15567531615017842964.f1 j = j + j ^ 2 % 7 := by
    intro j
    simp only [A047343.P15567531615017842964.f1, SequenceMachineLib.memo_apply]
  have hsq : ∀ j : ℕ, j ^ 2 % 7 = (j % 7) ^ 2 % 7 := by
    intro j
    simp [pow_two, Nat.mul_mod]
  have hfmod : ∀ j : ℕ, A047343.P15567531615017842964.f1 j % 7 = 0 ∨ A047343.P15567531615017842964.f1 j % 7 = 2 ∨ A047343.P15567531615017842964.f1 j % 7 = 5 ∨ A047343.P15567531615017842964.f1 j % 7 = 6 := by
    intro j
    have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
      have hlt : j % 7 < 7 := Nat.mod_lt j (by norm_num)
      omega
    have hsqj := hsq j
    rcases hcases with h | h | h | h | h | h | h <;> rw [h] at hsqj <;> norm_num at hsqj <;> rw [hf1 j, hsqj] <;> omega
  have hex : ∀ x : ℕ, x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 → ∃ j, A047343.P15567531615017842964.f1 j = x := by
    intro x hx
    rcases hx with h | h | h | h
    · refine ⟨x, ?_⟩
      have hs : x ^ 2 % 7 = 0 := by
        rw [hsq x, h]
        norm_num
      rw [hf1 x, hs]
      simp
    · refine ⟨x - 1, ?_⟩
      have hm1 : (x - 1) % 7 = 1 := by omega
      have hs : (x - 1) ^ 2 % 7 = 1 := by
        rw [hsq (x - 1), hm1]
        norm_num
      rw [hf1 (x - 1), hs]
      omega
    · refine ⟨x - 2, ?_⟩
      have hm2 : (x - 2) % 7 = 3 := by omega
      have hs : (x - 2) ^ 2 % 7 = 2 := by
        rw [hsq (x - 2), hm2]
        norm_num
      rw [hf1 (x - 2), hs]
      omega
    · refine ⟨x - 4, ?_⟩
      have hm4 : (x - 4) % 7 = 2 := by omega
      have hs : (x - 4) ^ 2 % 7 = 4 := by
        rw [hsq (x - 4), hm4]
        norm_num
      rw [hf1 (x - 4), hs]
      omega
  have hp_iff : ∀ x : ℕ, (∀ j, A047343.P15567531615017842964.f1 j ≠ x) ↔ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro hx
      by_contra hnot
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      have hother : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      obtain ⟨j, hj⟩ := hex x hother
      exact hx j hj
    · intro hx j hj
      have h1 := hfmod j
      rw [hj] at h1
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, A047343.P15567531615017842964.f1 j ≠ x) m = (m + 5) / 7 + (m + 3) / 7 + (m + 2) / 7 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hp : ∀ j, A047343.P15567531615017842964.f1 j ≠ m
      · rw [if_pos hp]
        have hm : m % 7 = 1 ∨ m % 7 = 3 ∨ m % 7 = 4 := (hp_iff m).mp hp
        omega
      · rw [if_neg hp]
        have hm : ¬ (m % 7 = 1 ∨ m % 7 = 3 ∨ m % 7 = 4) := fun h => hp ((hp_iff m).mpr h)
        omega
  have hb0 : A047343.P17643466756452464864.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047343.P17643466756452464864.a] using h
  have hb1 : A047343.P17643466756452464864.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047343.P17643466756452464864.a] using h
  have hb2 : A047343.P17643466756452464864.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047343.P17643466756452464864.a] using h
  have hb3 : A047343.P17643466756452464864.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047343.P17643466756452464864.a] using h
  have hb : ∀ m : ℕ, A047343.P17643466756452464864.a m = ((7 * (m / 3) + 1 + m % 3 + (m % 3 + 1) / 2 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm4 : m < 4
      · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
      · have hrec : A047343.P17643466756452464864.a m = A047343.P17643466756452464864.a (m - 1) + A047343.P17643466756452464864.a (m - 3) - A047343.P17643466756452464864.a (m - 4) := by
          have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by show (4 : ℕ) ≤ m; omega)
          dsimp only at h
          rw [if_pos (by omega : m - 1 < m), if_pos (by omega : m - 3 < m), if_pos (by omega : m - 4 < m)] at h
          exact h
        rw [hrec, IH (m - 1) (by omega), IH (m - 3) (by omega), IH (m - 4) (by omega)]
        have hcases3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
          have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
          omega
        rcases hcases3 with h | h | h
        · have e1 : (m - 1) % 3 = 2 := by omega
          have e3 : (m - 3) % 3 = 0 := by omega
          have e4 : (m - 4) % 3 = 2 := by omega
          simp only [h, e1, e3, e4]
          push_cast
          omega
        · have e1 : (m - 1) % 3 = 0 := by omega
          have e3 : (m - 3) % 3 = 1 := by omega
          have e4 : (m - 4) % 3 = 0 := by omega
          simp only [h, e1, e3, e4]
          push_cast
          omega
        · have e1 : (m - 1) % 3 = 1 := by omega
          have e3 : (m - 3) % 3 = 2 := by omega
          have e4 : (m - 4) % 3 = 1 := by omega
          simp only [h, e1, e3, e4]
          push_cast
          omega
  have hpC : ∀ j, A047343.P15567531615017842964.f1 j ≠ (7 * (n / 3) + 1 + n % 3 + (n % 3 + 1) / 2) := by
    apply (hp_iff _).mpr
    have hcases3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      omega
    rcases hcases3 with h | h | h <;> simp only [h] <;> omega
  have hcountC : Nat.count (fun x => ∀ j, A047343.P15567531615017842964.f1 j ≠ x) (7 * (n / 3) + 1 + n % 3 + (n % 3 + 1) / 2) = n := by
    rw [hcount]
    have hcases3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      omega
    rcases hcases3 with h | h | h <;> simp only [h] <;> omega
  have hnth : Nat.nth (fun x => ∀ j, A047343.P15567531615017842964.f1 j ≠ x) n = (7 * (n / 3) + 1 + n % 3 + (n % 3 + 1) / 2) := by
    have h := Nat.nth_count (p := fun x => ∀ j, A047343.P15567531615017842964.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_nat : A047343.P15567531615017842964.a n = (7 * (n / 3) + 1 + n % 3 + (n % 3 + 1) / 2) := by
    simp only [A047343.P15567531615017842964.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047343 (n + 1) = ((7 * (n / 3) + 1 + n % 3 + (n % 3 + 1) / 2 : ℕ) : ℤ) := by
    simp only [A047343, Nat.add_sub_cancel]
    exact hb n
  rw [ha_nat, hRHS]
