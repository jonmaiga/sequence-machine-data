import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(3, n)-(n+2)]` -/
theorem A047251.P8847968100131250520.correct : A047251.P8847968100131250520.Spec := by
  classical
  have hf : ∀ j, P8847968100131250520.f1 j = (Nat.lcm 3 j : ℤ) - (j + 2 : ℤ) := by
    intro j
    simp [P8847968100131250520.f1]
  have hlcm_of_dvd : ∀ j, 3 ∣ j → Nat.lcm 3 j = j := by
    intro j hj
    exact Nat.dvd_antisymm (Nat.lcm_dvd hj dvd_rfl) (Nat.dvd_lcm_right 3 j)
  have hlcm_of_not_dvd : ∀ j, ¬ 3 ∣ j → Nat.lcm 3 j = 3 * j := by
    intro j hj
    have hcop : Nat.Coprime 3 j := by
      have hgcd : Nat.gcd 3 j ∣ 3 := Nat.gcd_dvd_left 3 j
      have hcases := (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hgcd
      rcases hcases with h | h
      · exact h
      · exfalso
        apply hj
        have hd := Nat.gcd_dvd_right 3 j
        rw [h] at hd
        exact hd
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_mul_right 3 j) ⟨3, by ring⟩
    · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left 3 j) (Nat.dvd_lcm_right 3 j)
  have hex : ∀ x : ℕ, x % 6 = 0 ∨ x % 6 = 2 → ∃ j, P8847968100131250520.f1 j = (x : ℤ) := by
    intro x hxmod
    refine ⟨(x + 2) / 2, ?_⟩
    have hjnot : ¬ 3 ∣ (x + 2) / 2 := by
      intro hd
      obtain ⟨k, hk⟩ := hd
      omega
    rw [hf, hlcm_of_not_dvd _ hjnot]
    push_cast
    omega
  have hiff : ∀ x : ℕ, (∀ j, P8847968100131250520.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 0 ∧ x % 6 ≠ 2 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro h0
        obtain ⟨j, hj⟩ := hex x (Or.inl h0)
        exact hx j hj
      · intro h2
        obtain ⟨j, hj⟩ := hex x (Or.inr h2)
        exact hx j hj
    · intro hx j hj
      by_cases hdvd : 3 ∣ j
      · rw [hf, hlcm_of_dvd j hdvd] at hj
        push_cast at hj
        omega
      · rw [hf, hlcm_of_not_dvd j hdvd] at hj
        have hjmod : j % 3 = 1 ∨ j % 3 = 2 := by
          have hne : j % 3 ≠ 0 := by
            intro h0
            apply hdvd
            exact ⟨j / 3, by omega⟩
          omega
        push_cast at hj
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P8847968100131250520.f1 j ≠ (x : ℤ)) m = 2 * m / 3 - (if m % 6 = 3 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hcase : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hcase with hm6 | hm6 | hm6 | hm6 | hm6 | hm6
      · have hp : ¬ (∀ j, P8847968100131250520.f1 j ≠ (m : ℤ)) := by
          intro h
          obtain ⟨h0, h2⟩ := (hiff m).mp h
          omega
        rw [if_neg hp, if_neg (show ¬ ((m + 1) % 6 = 3) by omega), if_neg (show ¬ (m % 6 = 3) by omega)]
        omega
      · have hp : ∀ j, P8847968100131250520.f1 j ≠ (m : ℤ) := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp, if_neg (show ¬ ((m + 1) % 6 = 3) by omega), if_neg (show ¬ (m % 6 = 3) by omega)]
        omega
      · have hp : ¬ (∀ j, P8847968100131250520.f1 j ≠ (m : ℤ)) := by
          intro h
          obtain ⟨h0, h2⟩ := (hiff m).mp h
          omega
        rw [if_neg hp, if_pos (show (m + 1) % 6 = 3 by omega), if_neg (show ¬ (m % 6 = 3) by omega)]
        omega
      · have hp : ∀ j, P8847968100131250520.f1 j ≠ (m : ℤ) := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp, if_neg (show ¬ ((m + 1) % 6 = 3) by omega), if_pos (show m % 6 = 3 by omega)]
        omega
      · have hp : ∀ j, P8847968100131250520.f1 j ≠ (m : ℤ) := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp, if_neg (show ¬ ((m + 1) % 6 = 3) by omega), if_neg (show ¬ (m % 6 = 3) by omega)]
        omega
      · have hp : ∀ j, P8847968100131250520.f1 j ≠ (m : ℤ) := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp, if_neg (show ¬ ((m + 1) % 6 = 3) by omega), if_neg (show ¬ (m % 6 = 3) by omega)]
        omega
  have hpg : ∀ n, ∀ j, P8847968100131250520.f1 j ≠ ((6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5) : ℕ) : ℤ) := by
    intro n
    apply (hiff _).mpr
    have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hc with h | h | h | h
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 1 := by simp [h]
      rw [hG]
      refine ⟨?_, ?_⟩ <;> omega
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 3 := by simp [h]
      rw [hG]
      refine ⟨?_, ?_⟩ <;> omega
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 4 := by simp [h]
      rw [hG]
      refine ⟨?_, ?_⟩ <;> omega
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 5 := by simp [h]
      rw [hG]
      refine ⟨?_, ?_⟩ <;> omega
  have hcg : ∀ n, Nat.count (fun x : ℕ => ∀ j, P8847968100131250520.f1 j ≠ (x : ℤ)) (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = n := by
    intro n
    rw [hcount]
    have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hc with h | h | h | h
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 1 := by simp [h]
      rw [hG]
      split_ifs with hif <;> omega
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 3 := by simp [h]
      rw [hG]
      split_ifs with hif <;> omega
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 4 := by simp [h]
      rw [hG]
      split_ifs with hif <;> omega
    · have hG : (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5)) = 6 * (n / 4) + 5 := by simp [h]
      rw [hG]
      split_ifs with hif <;> omega
  have ha : ∀ n, P8847968100131250520.a n = 6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5) := by
    intro n
    have hnth : Nat.nth (fun x : ℕ => ∀ j, P8847968100131250520.f1 j ≠ (x : ℤ)) n = 6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5) := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P8847968100131250520.f1 j ≠ (x : ℤ)) (hpg n)
      rw [hcg n] at h
      exact h
    simp only [P8847968100131250520.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth]
  have hs0 : P12400982931357912050.a 0 = 1 := by
    show SequenceMachineLib.rec ([1, 3, 4, 5] : List ℤ) _ 0 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hs1 : P12400982931357912050.a 1 = 3 := by
    show SequenceMachineLib.rec ([1, 3, 4, 5] : List ℤ) _ 1 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hs2 : P12400982931357912050.a 2 = 4 := by
    show SequenceMachineLib.rec ([1, 3, 4, 5] : List ℤ) _ 2 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hs3 : P12400982931357912050.a 3 = 5 := by
    show SequenceMachineLib.rec ([1, 3, 4, 5] : List ℤ) _ 3 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hseq : ∀ n, P12400982931357912050.a n = ((6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 5) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hs0]; decide
        · rw [hs1]; decide
        · rw [hs2]; decide
        · rw [hs3]; decide
      · have hn4 : 4 ≤ n := by omega
        have hstep : P12400982931357912050.a n = 2 * P12400982931357912050.a (n - 1) - 2 * P12400982931357912050.a (n - 2) + 2 * P12400982931357912050.a (n - 3) - P12400982931357912050.a (n - 4) := by
          unfold P12400982931357912050.a
          rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn4)]
          have h1 : n - 1 < n := by omega
          have h2 : n - 2 < n := by omega
          have h3 : n - 3 < n := by omega
          have h4 : n - 4 < n := by omega
          simp [h1, h2, h3, h4]
        rw [hstep, ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hc with h | h | h | h
        · have e1 : (n - 1) % 4 = 3 := by omega
          have e2 : (n - 2) % 4 = 2 := by omega
          have e3 : (n - 3) % 4 = 1 := by omega
          have e4 : (n - 4) % 4 = 0 := by omega
          simp [h, e1, e2, e3, e4]
          push_cast
          omega
        · have e1 : (n - 1) % 4 = 0 := by omega
          have e2 : (n - 2) % 4 = 3 := by omega
          have e3 : (n - 3) % 4 = 2 := by omega
          have e4 : (n - 4) % 4 = 1 := by omega
          simp [h, e1, e2, e3, e4]
          push_cast
          omega
        · have e1 : (n - 1) % 4 = 1 := by omega
          have e2 : (n - 2) % 4 = 0 := by omega
          have e3 : (n - 3) % 4 = 3 := by omega
          have e4 : (n - 4) % 4 = 2 := by omega
          simp [h, e1, e2, e3, e4]
          push_cast
          omega
        · have e1 : (n - 1) % 4 = 2 := by omega
          have e2 : (n - 2) % 4 = 1 := by omega
          have e3 : (n - 3) % 4 = 0 := by omega
          have e4 : (n - 4) % 4 = 3 := by omega
          simp [h, e1, e2, e3, e4]
          push_cast
          omega
  intro n
  have hA : A047251 (n + 1) = P12400982931357912050.a n := rfl
  rw [hA, ha, hseq]
