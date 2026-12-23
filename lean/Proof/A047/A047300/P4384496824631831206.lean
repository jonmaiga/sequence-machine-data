import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047384(n+1)]` -/
theorem A047300.P4384496824631831206.correct : A047300.P4384496824631831206.Spec := by
  classical
  have hb : ∀ n, A047384.P10593190463419592005.a n =
      7 * ((n / 3 : ℕ) : ℤ) + (if n % 3 = 0 then (0 : ℤ) else if n % 3 = 1 then (1 : ℤ) else (5 : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [A047384.P10593190463419592005.a, SequenceMachineLib.rec_of_lt]
      · have hrec : A047384.P10593190463419592005.a n =
            A047384.P10593190463419592005.a (n - 1) + A047384.P10593190463419592005.a (n - 3) -
              A047384.P10593190463419592005.a (n - 4) := by
          have hlen : ([0, 1, 5, 7] : List ℤ).length ≤ n := by simp <;> omega
          simp only [A047384.P10593190463419592005.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          dsimp only
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
          have hlt : n % 3 < 3 := Nat.mod_lt n (show 0 < 3 by norm_num)
          omega
        rcases hm with hm | hm | hm
        · have a1 : (n - 1) % 3 = 2 := by omega
          have a3 : (n - 3) % 3 = 0 := by omega
          have a4 : (n - 4) % 3 = 2 := by omega
          simp [hm, a1, a3, a4] <;> omega
        · have a1 : (n - 1) % 3 = 0 := by omega
          have a3 : (n - 3) % 3 = 1 := by omega
          have a4 : (n - 4) % 3 = 0 := by omega
          simp [hm, a1, a3, a4] <;> omega
        · have a1 : (n - 1) % 3 = 1 := by omega
          have a3 : (n - 3) % 3 = 2 := by omega
          have a4 : (n - 4) % 3 = 1 := by omega
          simp [hm, a1, a3, a4] <;> omega
  have ha : ∀ n, A047300.P18184211925873026198.a n =
      7 * ((n / 4 : ℕ) : ℤ) + (if n % 4 = 0 then (2 : ℤ) else if n % 4 = 1 then (3 : ℤ) else if n % 4 = 2 then (4 : ℤ) else (6 : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [A047300.P18184211925873026198.a, SequenceMachineLib.rec_of_lt]
      · have hrec : A047300.P18184211925873026198.a n =
            A047300.P18184211925873026198.a (n - 1) + A047300.P18184211925873026198.a (n - 4) -
              A047300.P18184211925873026198.a (n - 5) := by
          have hlen : ([2, 3, 4, 6, 9] : List ℤ).length ≤ n := by simp <;> omega
          simp only [A047300.P18184211925873026198.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          dsimp only
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega), if_pos (show n - 5 < n by omega)]
        rw [hrec, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
          have hlt : n % 4 < 4 := Nat.mod_lt n (show 0 < 4 by norm_num)
          omega
        rcases hm with hm | hm | hm | hm
        · have a1 : (n - 1) % 4 = 3 := by omega
          have a4 : (n - 4) % 4 = 0 := by omega
          have a5 : (n - 5) % 4 = 3 := by omega
          simp [hm, a1, a4, a5] <;> omega
        · have a1 : (n - 1) % 4 = 0 := by omega
          have a4 : (n - 4) % 4 = 1 := by omega
          have a5 : (n - 5) % 4 = 0 := by omega
          simp [hm, a1, a4, a5] <;> omega
        · have a1 : (n - 1) % 4 = 1 := by omega
          have a4 : (n - 4) % 4 = 2 := by omega
          have a5 : (n - 5) % 4 = 1 := by omega
          simp [hm, a1, a4, a5] <;> omega
        · have a1 : (n - 1) % 4 = 2 := by omega
          have a4 : (n - 4) % 4 = 3 := by omega
          have a5 : (n - 5) % 4 = 2 := by omega
          simp [hm, a1, a4, a5] <;> omega
  have hf : ∀ j, P4384496824631831206.f1 j = A047384.P10593190463419592005.a j := by
    intro j
    have hj : j + 1 - 1 = j := by omega
    simp [P4384496824631831206.f1, A047384, hj]
  have hp : ∀ x : ℕ, (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) ↔
      (x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro hx
      have hm : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt : x % 7 < 7 := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hm with hm | hm | hm | hm | hm | hm | hm
      · exfalso
        apply hx (3 * (x / 7))
        rw [hf (3 * (x / 7)), hb (3 * (x / 7))]
        have d1 : (3 * (x / 7)) / 3 = x / 7 := by omega
        have d2 : (3 * (x / 7)) % 3 = 0 := by omega
        simp [d1, d2] <;> omega
      · exfalso
        apply hx (3 * (x / 7) + 1)
        rw [hf (3 * (x / 7) + 1), hb (3 * (x / 7) + 1)]
        have d1 : (3 * (x / 7) + 1) / 3 = x / 7 := by omega
        have d2 : (3 * (x / 7) + 1) % 3 = 1 := by omega
        simp [d1, d2] <;> omega
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exfalso
        apply hx (3 * (x / 7) + 2)
        rw [hf (3 * (x / 7) + 2), hb (3 * (x / 7) + 2)]
        have d1 : (3 * (x / 7) + 2) / 3 = x / 7 := by omega
        have d2 : (3 * (x / 7) + 2) % 3 = 2 := by omega
        simp [d1, d2] <;> omega
      · exact Or.inr (Or.inr (Or.inr hm))
    · intro hx j hjeq
      rw [hf j, hb j] at hjeq
      have hm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
        have hlt : j % 3 < 3 := Nat.mod_lt j (show 0 < 3 by norm_num)
        omega
      rcases hm with hm | hm | hm
      · have hxmod : x % 7 = 0 := by omega
        rcases hx with hx | hx | hx | hx <;> omega
      · have hxmod : x % 7 = 1 := by omega
        rcases hx with hx | hx | hx | hx <;> omega
      · have hxmod : x % 7 = 5 := by omega
        rcases hx with hx | hx | hx | hx <;> omega
  have hcount_formula : ∀ x : ℕ, Nat.count (fun x => ∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) x =
      4 * (x / 7) + (if x % 7 ≤ 2 then 0 else if x % 7 = 3 then 1 else if x % 7 = 4 then 2 else 3) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Nat.count_succ, ih]
      have hm : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt : x % 7 < 7 := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hm with hm | hm | hm | hm | hm | hm | hm
      · have h1 : (x + 1) % 7 = 1 := by omega
        have h2 : (x + 1) / 7 = x / 7 := by omega
        have hneg : ¬ (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) := by
          intro hpx
          have hmod := (hp x).mp hpx
          rcases hmod with h | h | h | h <;> omega
        simp [hneg, hm, h1, h2] <;> omega
      · have h1 : (x + 1) % 7 = 2 := by omega
        have h2 : (x + 1) / 7 = x / 7 := by omega
        have hneg : ¬ (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) := by
          intro hpx
          have hmod := (hp x).mp hpx
          rcases hmod with h | h | h | h <;> omega
        simp [hneg, hm, h1, h2] <;> omega
      · have h1 : (x + 1) % 7 = 3 := by omega
        have h2 : (x + 1) / 7 = x / 7 := by omega
        have hpos : (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) := (hp x).mpr (Or.inl hm)
        simp [hpos, hm, h1, h2] <;> omega
      · have h1 : (x + 1) % 7 = 4 := by omega
        have h2 : (x + 1) / 7 = x / 7 := by omega
        have hpos : (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) := (hp x).mpr (Or.inr (Or.inl hm))
        simp [hpos, hm, h1, h2] <;> omega
      · have h1 : (x + 1) % 7 = 5 := by omega
        have h2 : (x + 1) / 7 = x / 7 := by omega
        have hpos : (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) := (hp x).mpr (Or.inr (Or.inr (Or.inl hm)))
        simp [hpos, hm, h1, h2] <;> omega
      · have h1 : (x + 1) % 7 = 6 := by omega
        have h2 : (x + 1) / 7 = x / 7 := by omega
        have hneg : ¬ (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) := by
          intro hpx
          have hmod := (hp x).mp hpx
          rcases hmod with h | h | h | h <;> omega
        simp [hneg, hm, h1, h2] <;> omega
      · have h1 : (x + 1) % 7 = 0 := by omega
        have h2 : (x + 1) / 7 = x / 7 + 1 := by omega
        have hpos : (∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) := (hp x).mpr (Or.inr (Or.inr (Or.inr hm)))
        simp [hpos, hm, h1, h2] <;> omega
  have hAnat_p : ∀ n, (∀ j, P4384496824631831206.f1 j ≠
      ((7 * (n / 4) + (if n % 4 = 0 then 2 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 6) : ℕ) : ℤ)) := by
    intro n
    rw [hp]
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt : n % 4 < 4 := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hm with hm | hm | hm | hm <;> simp [hm] <;> omega
  have hAnat_count : ∀ n, Nat.count (fun x => ∀ j, P4384496824631831206.f1 j ≠ (x : ℤ))
      (7 * (n / 4) + (if n % 4 = 0 then 2 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 6)) = n := by
    intro n
    rw [hcount_formula]
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt : n % 4 < 4 := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hm with hm | hm | hm | hm <;> simp [hm] <;> omega
  have hAnat_nth : ∀ n, Nat.nth (fun x => ∀ j, P4384496824631831206.f1 j ≠ (x : ℤ)) n =
      7 * (n / 4) + (if n % 4 = 0 then 2 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 6) := by
    intro n
    have h : Nat.nth (fun x => ∀ j, P4384496824631831206.f1 j ≠ (x : ℤ))
        (Nat.count (fun x => ∀ j, P4384496824631831206.f1 j ≠ (x : ℤ))
          (7 * (n / 4) + (if n % 4 = 0 then 2 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 6))) =
        7 * (n / 4) + (if n % 4 = 0 then 2 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 6) := by
      first
        | exact Nat.nth_count (hAnat_p n)
        | exact Nat.nth_count_eq (hAnat_p n)
    rw [hAnat_count n] at h
    exact h
  have hsu : ∀ n, A047300 (n + 1) = A047300.P18184211925873026198.a n := by
    intro n
    have hn : n + 1 - 1 = n := by omega
    simp [A047300, hn]
  intro n
  simp only [P4384496824631831206.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  simp only [hAnat_nth n, hsu n, ha n]
  push_cast
  ring
