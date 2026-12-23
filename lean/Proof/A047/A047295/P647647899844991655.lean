import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3*comp[3*n]-n]` -/
theorem A047295.P647647899844991655.correct : A047295.P647647899844991655.Spec := by
  intro n
  classical
  have hf2 : ∀ j : ℕ, P647647899844991655.f2 j = 3 * j := by
    intro j
    simp only [P647647899844991655.f2, SequenceMachineLib.memo_apply]
  have hp2_iff : ∀ x : ℕ, (∀ j, P647647899844991655.f2 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 3)
      rw [hf2 (x / 3)]
      omega
    · intro hx j hj
      rw [hf2 j] at hj
      omega
  have hcount2 : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P647647899844991655.f2 j ≠ x) m = m - (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 3 = 0
      · have hpm : ¬ ∀ j, P647647899844991655.f2 j ≠ m :=
          fun hp => (hp2_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P647647899844991655.f2 j ≠ m := (hp2_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have ht_eq : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P647647899844991655.f2 j ≠ x) k = k + k / 2 + 1 := by
    intro k
    have hpC2 : ∀ j, P647647899844991655.f2 j ≠ k + k / 2 + 1 :=
      (hp2_iff _).mpr (by omega)
    have hcountC2 : Nat.count (fun x => ∀ j, P647647899844991655.f2 j ≠ x)
        (k + k / 2 + 1) = k := by
      rw [hcount2]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P647647899844991655.f2 j ≠ x) hpC2
    rw [hcountC2] at h
    exact h
  have hf1_eq : ∀ j : ℕ, P647647899844991655.f1 j =
      2 * (j : ℤ) + 3 * (((j / 2 : ℕ)) : ℤ) + 3 := by
    intro j
    simp only [P647647899844991655.f1, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, ht_eq]
    push_cast
    ring
  have hp1_iff : ∀ x : ℕ, (∀ j, P647647899844991655.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 3 ∧ x % 7 ≠ 5 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx3
        apply h (2 * (x / 7))
        rw [hf1_eq]
        have hdiv : (2 * (x / 7)) / 2 = x / 7 := by omega
        rw [hdiv]
        omega
      · intro hx5
        apply h (2 * (x / 7) + 1)
        rw [hf1_eq]
        have hdiv : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        rw [hdiv]
        omega
    · intro hx j hj
      obtain ⟨hx3, hx5⟩ := hx
      rw [hf1_eq j] at hj
      have hjmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
      have hxeq : x = 7 * (x / 7) + x % 7 := by omega
      have hj_eq_nat : j = 2 * (j / 2) + j % 2 := by omega
      rcases hjmod with hjm | hjm <;> rw [hjm] at hj_eq_nat <;> omega
  have hcount1 : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P647647899844991655.f1 j ≠ (x : ℤ)) m =
        5 * (m / 7) + (m % 7) - (m % 7) / 4 - (m % 7) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hpm : ∀ j, P647647899844991655.f1 j ≠ (m : ℤ)
      · rw [if_pos hpm]
        have hx := (hp1_iff m).mp hpm
        omega
      · rw [if_neg hpm]
        have hm : m % 7 = 3 ∨ m % 7 = 5 := by
          by_contra hc
          push_neg at hc
          exact hpm ((hp1_iff m).mpr hc)
        omega
  have hpCgen : ∀ q r : ℕ, r < 5 →
      ∀ j, P647647899844991655.f1 j ≠ ((7 * q + r + r / 3 + r / 4 : ℕ) : ℤ) := by
    intro q r hr
    apply (hp1_iff _).mpr
    interval_cases r <;> constructor <;> omega
  have hcountCgen : ∀ q r : ℕ, r < 5 →
      Nat.count (fun x => ∀ j, P647647899844991655.f1 j ≠ (x : ℤ))
        (7 * q + r + r / 3 + r / 4) = 5 * q + r := by
    intro q r hr
    rw [hcount1]
    interval_cases r <;> omega
  have ha_eq : ∀ k : ℕ, P647647899844991655.a k =
      Nat.nth (fun x => ∀ j, P647647899844991655.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P647647899844991655.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hpC : ∀ j, P647647899844991655.f1 j ≠
      ((7 * (n / 5) + n % 5 + (n % 5) / 3 + (n % 5) / 4 : ℕ) : ℤ) :=
    hpCgen (n / 5) (n % 5) (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P647647899844991655.f1 j ≠ (x : ℤ))
      (7 * (n / 5) + n % 5 + (n % 5) / 3 + (n % 5) / 4) = n := by
    have h := hcountCgen (n / 5) (n % 5) (by omega)
    rw [h]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P647647899844991655.f1 j ≠ (x : ℤ)) n =
      7 * (n / 5) + n % 5 + (n % 5) / 3 + (n % 5) / 4 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P647647899844991655.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hnum0 : List.getD [0, 1, 1, 2, 2, 1] 0 0 = 0 := rfl
  have hnum1 : List.getD [0, 1, 1, 2, 2, 1] 1 0 = 1 := rfl
  have hnum2 : List.getD [0, 1, 1, 2, 2, 1] 2 0 = 1 := rfl
  have hnum3 : List.getD [0, 1, 1, 2, 2, 1] 3 0 = 2 := rfl
  have hnum4 : List.getD [0, 1, 1, 2, 2, 1] 4 0 = 2 := rfl
  have hnum5 : List.getD [0, 1, 1, 2, 2, 1] 5 0 = 1 := rfl
  have hden1 : List.getD [1, -1, 0, 0, 0, -1, 1] 1 0 = -1 := rfl
  have hden2 : List.getD [1, -1, 0, 0, 0, -1, 1] 2 0 = 0 := rfl
  have hden3 : List.getD [1, -1, 0, 0, 0, -1, 1] 3 0 = 0 := rfl
  have hden4 : List.getD [1, -1, 0, 0, 0, -1, 1] 4 0 = 0 := rfl
  have hden5 : List.getD [1, -1, 0, 0, 0, -1, 1] 5 0 = -1 := rfl
  have hden6 : List.getD [1, -1, 0, 0, 0, -1, 1] 6 0 = 1 := rfl
  have hb0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero, hnum0]
  have hb1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hden1, hnum1]
  have hb2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hden1, hden2, hnum2]
  have hb3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hden1, hden2, hden3, hnum3]
  have hb4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hden1, hden2, hden3, hden4, hnum4]
  have hb5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, hden1, hden2, hden3, hden4, hden5, hnum5]
  have hB : ∀ k : ℕ, SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] k =
      ((7 * (k / 5) + k % 5 + (k % 5) / 3 + (k % 5) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5]
      · have hk6 : 6 ≤ k := by omega
        have hrec := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1]
          [1, -1, 0, 0, 0, -1, 1] k (by simp; omega) (by simp; omega)
        have hrec2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] k =
            SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 1) +
            SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 5) -
            SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 6) := by
          simp [Finset.sum_range_succ, hden1, hden2, hden3, hden4, hden5, hden6] at hrec
          linarith [hrec]
        rw [hrec2, IH (k - 1) (by omega), IH (k - 5) (by omega), IH (k - 6) (by omega)]
        have hnat : (7 * (k / 5) + k % 5 + (k % 5) / 3 + (k % 5) / 4) +
            (7 * ((k - 6) / 5) + (k - 6) % 5 + ((k - 6) % 5) / 3 + ((k - 6) % 5) / 4) =
            (7 * ((k - 1) / 5) + (k - 1) % 5 + ((k - 1) % 5) / 3 + ((k - 1) % 5) / 4) +
            (7 * ((k - 5) / 5) + (k - 5) % 5 + ((k - 5) % 5) / 3 + ((k - 5) % 5) / 4) := by
          omega
        have hcast : (((7 * (k / 5) + k % 5 + (k % 5) / 3 + (k % 5) / 4) +
            (7 * ((k - 6) / 5) + (k - 6) % 5 + ((k - 6) % 5) / 3 + ((k - 6) % 5) / 4) : ℕ) : ℤ) =
            (((7 * ((k - 1) / 5) + (k - 1) % 5 + ((k - 1) % 5) / 3 + ((k - 1) % 5) / 4) +
            (7 * ((k - 5) / 5) + (k - 5) % 5 + ((k - 5) % 5) / 3 + ((k - 5) % 5) / 4) : ℕ) : ℤ) := by
          exact_mod_cast hnat
        push_cast at hcast
        push_cast
        linarith [hcast]
  have hb_def : ∀ k : ℕ, P5352639374162182621.a k =
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    simp only [P5352639374162182621.a, SequenceMachineLib.memo_apply]
  have hA : ∀ k : ℕ, A047295 (k + 1) =
      SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    have h1 : A047295 (k + 1) = P5352639374162182621.a (k + 1 - 1) := rfl
    rw [h1]
    simp only [Nat.add_sub_cancel]
    exact hb_def k
  rw [ha_eq n, hnth, hA n, hB n]
