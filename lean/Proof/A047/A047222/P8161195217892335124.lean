import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val((2*n)²+1, 5), 1]` -/
theorem A047222.P8161195217892335124.correct : A047222.P8161195217892335124.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 5 ∣ l →
      SequenceMachineLib.valuation l 5 = SequenceMachineLib.valuation (l / 5) 5 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hdvd : ∀ j : ℕ, (5 ∣ (2 * j) ^ 2 + 1) ↔ (j % 5 = 1 ∨ j % 5 = 4) := by
    intro j
    obtain ⟨q, r, hr, hj⟩ : ∃ q r, r < 5 ∧ j = 5 * q + r :=
      ⟨j / 5, j % 5, by omega, by omega⟩
    subst hj
    have hqeq : (5 * q + r) % 5 = r := by omega
    have heq : (2 * (5 * q + r)) ^ 2 + 1 = 5 * (20 * q ^ 2 + 8 * q * r) + (4 * r ^ 2 + 1) := by ring
    rw [heq, hqeq]
    interval_cases r <;> omega
  have hP : ∀ j : ℕ, (P8161195217892335124.f1 j < P8161195217892335124.f2 j) ↔
      (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3) := by
    intro j
    have hf1 : P8161195217892335124.f1 j =
        SequenceMachineLib.valuation ((2 * j) ^ 2 + 1) 5 := by
      simp [P8161195217892335124.f1]
    have hf2 : P8161195217892335124.f2 j = 1 := by
      simp [P8161195217892335124.f2]
    rw [hf1, hf2]
    constructor
    · intro hlt
      have hndvd : ¬ 5 ∣ (2 * j) ^ 2 + 1 := by
        intro hd
        have hpos : 0 < (2 * j) ^ 2 + 1 := by omega
        have hstepv := hv_step _ hpos hd
        omega
      have hnot : ¬ (j % 5 = 1 ∨ j % 5 = 4) := by
        intro hbad
        exact hndvd ((hdvd j).mpr hbad)
      omega
    · intro hm
      have hndvd : ¬ 5 ∣ (2 * j) ^ 2 + 1 := by
        intro hd
        have hbad := (hdvd j).mp hd
        omega
      have hv0v := hv0 _ hndvd
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun j => P8161195217892335124.f1 j < P8161195217892335124.f2 j) m =
        m - (2 * (m / 5) + if 2 ≤ m % 5 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hP]
      split_ifs <;> omega
  have hnth : ∀ n : ℕ,
      Nat.nth (fun j => P8161195217892335124.f1 j < P8161195217892335124.f2 j) n =
        5 * (n / 3) + n % 3 + (n % 3 + 1) / 2 := by
    intro n
    obtain ⟨k, t, ht, hn⟩ : ∃ k t, t < 3 ∧ n = 3 * k + t :=
      ⟨n / 3, n % 3, by omega, by omega⟩
    have hpE : (fun j => P8161195217892335124.f1 j < P8161195217892335124.f2 j)
        (5 * (n / 3) + n % 3 + (n % 3 + 1) / 2) := by
      apply (hP _).mpr
      subst hn
      interval_cases t <;> omega
    have hcountE : Nat.count
        (fun j => P8161195217892335124.f1 j < P8161195217892335124.f2 j)
        (5 * (n / 3) + n % 3 + (n % 3 + 1) / 2) = n := by
      rw [hcount]
      subst hn
      interval_cases t <;> split_ifs <;> omega
    have hnc : Nat.nth (fun j => P8161195217892335124.f1 j < P8161195217892335124.f2 j)
        (Nat.count (fun j => P8161195217892335124.f1 j < P8161195217892335124.f2 j)
          (5 * (n / 3) + n % 3 + (n % 3 + 1) / 2)) =
        5 * (n / 3) + n % 3 + (n % 3 + 1) / 2 :=
      Nat.nth_count hpE
    rw [hcountE] at hnc
    exact hnc
  have hrec : ∀ n : ℕ,
      SequenceMachineLib.rec ([0, 2, 3, 5] : List ℤ)
        (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) n =
        (((5 * (n / 3) + n % 3 + (n % 3 + 1) / 2 : ℕ)) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> norm_num [SequenceMachineLib.rec_of_lt]
      · have hlen : ([0, 2, 3, 5] : List ℤ).length ≤ n := by
          simp
          omega
        have hstep := SequenceMachineLib.rec_of_le ([0, 2, 3, 5] : List ℤ)
          (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) hlen
        rw [hstep]
        simp only [show n - 1 < n by omega, show n - 3 < n by omega,
          show n - 4 < n by omega, ↓reduceIte]
        rw [ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        push_cast
        omega
  simp only [P8161195217892335124.a, A047222,
    A047222.P6769316524413247814.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnth n]
  exact (hrec n).symm
