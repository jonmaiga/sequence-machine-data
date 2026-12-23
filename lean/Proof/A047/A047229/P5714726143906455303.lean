import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[gcd(9, n+2)+2*n]` -/
theorem A047229.P5714726143906455303.correct : A047229.P5714726143906455303.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P5714726143906455303.f1 j = Nat.gcd 9 (j + 2) + 2 * j := by
    intro j
    simp only [P5714726143906455303.f1, SequenceMachineLib.memo_apply]
  have hgcd_cases : ∀ j : ℕ,
      Nat.gcd 9 (j + 2) = 1 ∨ Nat.gcd 9 (j + 2) = 3 ∨ Nat.gcd 9 (j + 2) = 9 := by
    intro j
    generalize hg : Nat.gcd 9 (j + 2) = g
    have hdvd : g ∣ 9 := by
      rw [← hg]
      exact Nat.gcd_dvd_left 9 (j + 2)
    have hle : g ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases g <;> omega
  have h3_of_gcd : ∀ j : ℕ,
      Nat.gcd 9 (j + 2) = 3 ∨ Nat.gcd 9 (j + 2) = 9 → 3 ∣ j + 2 := by
    intro j hj
    have hd := Nat.gcd_dvd_right 9 (j + 2)
    rcases hj with hj | hj <;> rw [hj] at hd
    · exact hd
    · exact dvd_trans (by norm_num) hd
  have hgcd_of_not3 : ∀ j : ℕ, ¬ 3 ∣ j + 2 → Nat.gcd 9 (j + 2) = 1 := by
    intro j hj
    rcases hgcd_cases j with h | h | h
    · exact h
    · exact absurd (h3_of_gcd j (Or.inl h)) hj
    · exact absurd (h3_of_gcd j (Or.inr h)) hj
  have hnot3_of_gcd1 : ∀ j : ℕ, Nat.gcd 9 (j + 2) = 1 → ¬ 3 ∣ j + 2 := by
    intro j hj h3
    have hdvd3 : 3 ∣ Nat.gcd 9 (j + 2) := Nat.dvd_gcd (by norm_num) h3
    rw [hj] at hdvd3
    norm_num at hdvd3
  have hex : ∀ x : ℕ, (∃ j, P5714726143906455303.f1 j = x) ↔ x % 2 = 1 ∧ x % 6 ≠ 3 := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      rw [hf1 j] at hj
      rcases hgcd_cases j with hg | hg | hg
      · have h3 := hnot3_of_gcd1 j hg
        rw [hg] at hj
        constructor <;> omega
      · have h3 := h3_of_gcd j (Or.inl hg)
        rw [hg] at hj
        constructor <;> omega
      · have h3 := h3_of_gcd j (Or.inr hg)
        rw [hg] at hj
        constructor <;> omega
    · intro hx
      obtain ⟨hx2, hx6⟩ := hx
      refine ⟨(x - 1) / 2, ?_⟩
      have hnot3 : ¬ 3 ∣ (x - 1) / 2 + 2 := by omega
      have hg1 := hgcd_of_not3 ((x - 1) / 2) hnot3
      rw [hf1, hg1]
      omega
  have hp_iff : ∀ x : ℕ, (∀ j, P5714726143906455303.f1 j ≠ x) ↔ x % 2 = 0 ∨ x % 6 = 3 := by
    intro x
    have hnot : (∀ j, P5714726143906455303.f1 j ≠ x) ↔
        ¬ ∃ j, P5714726143906455303.f1 j = x := by
      simp only [not_exists]
    rw [hnot, hex x]
    omega
  have ha_eq : ∀ k : ℕ, P5714726143906455303.a k =
      Nat.nth (fun x => ∀ j, P5714726143906455303.f1 j ≠ x) k := by
    intro k
    simp only [P5714726143906455303.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P5714726143906455303.f1 j ≠ x) m =
        4 * (m / 6) + min (m % 6) 1 + min (m % 6 - 2) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 2 = 0 ∨ m % 6 = 3
      · have hpm : ∀ j, P5714726143906455303.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P5714726143906455303.f1 j ≠ m :=
          fun h => hm ((hp_iff m).mp h)
        rw [if_neg hpm]
        omega
  have hpV : ∀ j, P5714726143906455303.f1 j ≠ 6 * (n / 4) + n % 4 + min (n % 4) 1 := by
    apply (hp_iff _).mpr
    omega
  have hcountV : Nat.count (fun x => ∀ j, P5714726143906455303.f1 j ≠ x)
      (6 * (n / 4) + n % 4 + min (n % 4) 1) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P5714726143906455303.f1 j ≠ x) n =
      6 * (n / 4) + n % 4 + min (n % 4) 1 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P5714726143906455303.f1 j ≠ x) hpV
    rw [hcountV] at h
    exact h
  have hvb : ∀ k : ℕ, ((6 * (k / 4) + k % 4 + min (k % 4) 1 : ℕ) : ℤ) =
      A047229.P14164567933214653390.a k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 5
    · interval_cases k <;>
        norm_num [A047229.P14164567933214653390.a, SequenceMachineLib.rec_of_lt]
    · have hk5 : 5 ≤ k := by omega
      have hBk : A047229.P14164567933214653390.a k =
          A047229.P14164567933214653390.a (k - 1) +
            A047229.P14164567933214653390.a (k - 4) -
            A047229.P14164567933214653390.a (k - 5) := by
        have hrec := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk5)
        have h1 : k - 1 < k := by omega
        have h4 : k - 4 < k := by omega
        have h5 : k - 5 < k := by omega
        simpa [h1, h4, h5, A047229.P14164567933214653390.a] using hrec
      rw [hBk, ← IH (k - 1) (by omega), ← IH (k - 4) (by omega),
        ← IH (k - 5) (by omega)]
      omega
  rw [ha_eq n, hnth]
  have hA : A047229 (n + 1) = A047229.P14164567933214653390.a n := by
    simp [A047229]
  rw [hA]
  exact hvb n
