import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A166517(n)+2*n]` -/
theorem A047314.P13473320595365716781.correct : A047314.P13473320595365716781.Spec := by
  classical
  have hA0 : A166517 0 = 2 := by
    unfold A166517 A166517.P7976499052412207268.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hAstep : ∀ m : ℕ, 1 ≤ m → A166517 m = 3 * (m : ℤ) - A166517 (m - 1) := by
    intro m hm
    unfold A166517 A166517.P7976499052412207268.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    simp [show m - 1 < m by omega]
  have hA1 : A166517 1 = 1 := by
    have h := hAstep 1 (by omega)
    rw [show (1 : ℕ) - 1 = 0 from rfl, hA0] at h
    omega
  have hform : ∀ k : ℕ, A166517 (2 * k) = 3 * (k : ℤ) + 2 ∧
      A166517 (2 * k + 1) = 3 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      constructor <;> simp [hA0, hA1]
    | succ k ih =>
      have heven : A166517 (2 * (k + 1)) = 3 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have h := hAstep (2 * (k + 1)) (by omega)
        have hm1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hm1, ih.2] at h
        push_cast at h
        push_cast
        omega
      have hodd : A166517 (2 * (k + 1) + 1) = 3 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hAstep (2 * (k + 1) + 1) (by omega)
        have hm1 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [hm1, heven] at h
        push_cast at h
        push_cast
        omega
      exact ⟨heven, hodd⟩
  have hf1_even : ∀ k : ℕ, P13473320595365716781.f1 (2 * k) = 7 * (k : ℤ) + 2 := by
    intro k
    simp only [P13473320595365716781.f1, SequenceMachineLib.memo_apply]
    rw [(hform k).1]
    push_cast
    ring
  have hf1_odd : ∀ k : ℕ, P13473320595365716781.f1 (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    simp only [P13473320595365716781.f1, SequenceMachineLib.memo_apply]
    rw [(hform k).2]
    push_cast
    ring
  have hp_char : ∀ x : ℕ, (∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 2 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro hpx
      constructor
      · intro hx2
        have hxeq : x = 7 * (x / 7) + 2 := by omega
        have hj := hpx (2 * (x / 7))
        apply hj
        rw [hf1_even (x / 7)]
        omega
      · intro hx3
        have hxeq : x = 7 * (x / 7) + 3 := by omega
        have hj := hpx (2 * (x / 7) + 1)
        apply hj
        rw [hf1_odd (x / 7)]
        omega
    · rintro ⟨h2, h3⟩ j hj
      obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · rw [hk, hf1_even k] at hj
        have hx7 : x % 7 = 2 := by omega
        exact h2 hx7
      · rw [hk, hf1_odd k] at hj
        have hx7 : x % 7 = 3 := by omega
        exact h3 hx7
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ n, b n = 7 * (n / 5) +
      (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 4 else
        if n % 5 = 3 then 5 else 6) :=
    ⟨fun n => 7 * (n / 5) +
      (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 4 else
        if n % 5 = 3 then 5 else 6), fun n => rfl⟩
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) m =
      5 * (m / 7) + (if m % 7 = 0 then 0 else if m % 7 = 1 then 1 else if m % 7 = 2 then 2 else
        if m % 7 = 3 then 2 else if m % 7 = 4 then 2 else if m % 7 = 5 then 3 else 4) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hr7 : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
      rcases hr7 with hr | hr | hr | hr | hr | hr | hr
      · have hp : ∀ j, P13473320595365716781.f1 j ≠ (m : ℤ) := (hp_char m).mpr ⟨by omega, by omega⟩
        have e1 : (m + 1) % 7 = 1 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        simp [hp, hr, e1, e2] <;> omega
      · have hp : ∀ j, P13473320595365716781.f1 j ≠ (m : ℤ) := (hp_char m).mpr ⟨by omega, by omega⟩
        have e1 : (m + 1) % 7 = 2 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        simp [hp, hr, e1, e2] <;> omega
      · have hp : ¬ (∀ j, P13473320595365716781.f1 j ≠ (m : ℤ)) := by
          intro hcon
          have hcon2 := (hp_char m).mp hcon
          omega
        have e1 : (m + 1) % 7 = 3 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        simp [hp, hr, e1, e2] <;> omega
      · have hp : ¬ (∀ j, P13473320595365716781.f1 j ≠ (m : ℤ)) := by
          intro hcon
          have hcon2 := (hp_char m).mp hcon
          omega
        have e1 : (m + 1) % 7 = 4 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        simp [hp, hr, e1, e2] <;> omega
      · have hp : ∀ j, P13473320595365716781.f1 j ≠ (m : ℤ) := (hp_char m).mpr ⟨by omega, by omega⟩
        have e1 : (m + 1) % 7 = 5 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        simp [hp, hr, e1, e2] <;> omega
      · have hp : ∀ j, P13473320595365716781.f1 j ≠ (m : ℤ) := (hp_char m).mpr ⟨by omega, by omega⟩
        have e1 : (m + 1) % 7 = 6 := by omega
        have e2 : (m + 1) / 7 = m / 7 := by omega
        simp [hp, hr, e1, e2] <;> omega
      · have hp : ∀ j, P13473320595365716781.f1 j ≠ (m : ℤ) := (hp_char m).mpr ⟨by omega, by omega⟩
        have e1 : (m + 1) % 7 = 0 := by omega
        have e2 : (m + 1) / 7 = m / 7 + 1 := by omega
        simp [hp, hr, e1, e2] <;> omega
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) n = b n := by
    intro n
    have hr5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr5 with hr | hr | hr | hr | hr
    · have hb_eq : b n = 7 * (n / 5) + 0 := by simp [hb, hr]
      have hbmod : (b n) % 7 = 0 := by rw [hb_eq]; omega
      have hbdiv : (b n) / 7 = n / 5 := by rw [hb_eq]; omega
      have hpb : ∀ j, P13473320595365716781.f1 j ≠ (b n : ℤ) :=
        (hp_char (b n)).mpr ⟨by omega, by omega⟩
      have hcb : Nat.count (fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) (b n) = n := by
        have h := hcount (b n)
        rw [hbmod, hbdiv] at h
        simp at h
        have hn_eq : n = 5 * (n / 5) + 0 := by omega
        rw [h]
        omega
      have hnth_eq := Nat.nth_count (p := fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) hpb
      rw [hcb] at hnth_eq
      exact hnth_eq
    · have hb_eq : b n = 7 * (n / 5) + 1 := by simp [hb, hr]
      have hbmod : (b n) % 7 = 1 := by rw [hb_eq]; omega
      have hbdiv : (b n) / 7 = n / 5 := by rw [hb_eq]; omega
      have hpb : ∀ j, P13473320595365716781.f1 j ≠ (b n : ℤ) :=
        (hp_char (b n)).mpr ⟨by omega, by omega⟩
      have hcb : Nat.count (fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) (b n) = n := by
        have h := hcount (b n)
        rw [hbmod, hbdiv] at h
        simp at h
        have hn_eq : n = 5 * (n / 5) + 1 := by omega
        rw [h]
        omega
      have hnth_eq := Nat.nth_count (p := fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) hpb
      rw [hcb] at hnth_eq
      exact hnth_eq
    · have hb_eq : b n = 7 * (n / 5) + 4 := by simp [hb, hr]
      have hbmod : (b n) % 7 = 4 := by rw [hb_eq]; omega
      have hbdiv : (b n) / 7 = n / 5 := by rw [hb_eq]; omega
      have hpb : ∀ j, P13473320595365716781.f1 j ≠ (b n : ℤ) :=
        (hp_char (b n)).mpr ⟨by omega, by omega⟩
      have hcb : Nat.count (fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) (b n) = n := by
        have h := hcount (b n)
        rw [hbmod, hbdiv] at h
        simp at h
        have hn_eq : n = 5 * (n / 5) + 2 := by omega
        rw [h]
        omega
      have hnth_eq := Nat.nth_count (p := fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) hpb
      rw [hcb] at hnth_eq
      exact hnth_eq
    · have hb_eq : b n = 7 * (n / 5) + 5 := by simp [hb, hr]
      have hbmod : (b n) % 7 = 5 := by rw [hb_eq]; omega
      have hbdiv : (b n) / 7 = n / 5 := by rw [hb_eq]; omega
      have hpb : ∀ j, P13473320595365716781.f1 j ≠ (b n : ℤ) :=
        (hp_char (b n)).mpr ⟨by omega, by omega⟩
      have hcb : Nat.count (fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) (b n) = n := by
        have h := hcount (b n)
        rw [hbmod, hbdiv] at h
        simp at h
        have hn_eq : n = 5 * (n / 5) + 3 := by omega
        rw [h]
        omega
      have hnth_eq := Nat.nth_count (p := fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) hpb
      rw [hcb] at hnth_eq
      exact hnth_eq
    · have hb_eq : b n = 7 * (n / 5) + 6 := by simp [hb, hr]
      have hbmod : (b n) % 7 = 6 := by rw [hb_eq]; omega
      have hbdiv : (b n) / 7 = n / 5 := by rw [hb_eq]; omega
      have hpb : ∀ j, P13473320595365716781.f1 j ≠ (b n : ℤ) :=
        (hp_char (b n)).mpr ⟨by omega, by omega⟩
      have hcb : Nat.count (fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) (b n) = n := by
        have h := hcount (b n)
        rw [hbmod, hbdiv] at h
        simp at h
        have hn_eq : n = 5 * (n / 5) + 4 := by omega
        rw [h]
        omega
      have hnth_eq := Nat.nth_count (p := fun x : ℕ => ∀ j, P13473320595365716781.f1 j ≠ (x : ℤ)) hpb
      rw [hcb] at hnth_eq
      exact hnth_eq
  have hbrec : ∀ n : ℕ, 6 ≤ n → (b (n - 1) : ℤ) + (b (n - 5) : ℤ) - (b (n - 6) : ℤ) = (b n : ℤ) := by
    intro n hn
    have hr5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr5 with hr | hr | hr | hr | hr
    · have e1 : (n - 1) % 5 = 4 := by omega
      have e5 : (n - 5) % 5 = 0 := by omega
      have e6 : (n - 6) % 5 = 4 := by omega
      have en : b n = 7 * (n / 5) + 0 := by simp [hb, hr]
      have e1b : b (n - 1) = 7 * ((n - 1) / 5) + 6 := by simp [hb, e1]
      have e5b : b (n - 5) = 7 * ((n - 5) / 5) + 0 := by simp [hb, e5]
      have e6b : b (n - 6) = 7 * ((n - 6) / 5) + 6 := by simp [hb, e6]
      have d1 : (n - 1) / 5 = n / 5 - 1 := by omega
      have d5 : (n - 5) / 5 = n / 5 - 1 := by omega
      have d6 : (n - 6) / 5 = n / 5 - 2 := by omega
      rw [en, e1b, e5b, e6b, d1, d5, d6]
      push_cast
      omega
    · have e1 : (n - 1) % 5 = 0 := by omega
      have e5 : (n - 5) % 5 = 1 := by omega
      have e6 : (n - 6) % 5 = 0 := by omega
      have en : b n = 7 * (n / 5) + 1 := by simp [hb, hr]
      have e1b : b (n - 1) = 7 * ((n - 1) / 5) + 0 := by simp [hb, e1]
      have e5b : b (n - 5) = 7 * ((n - 5) / 5) + 1 := by simp [hb, e5]
      have e6b : b (n - 6) = 7 * ((n - 6) / 5) + 0 := by simp [hb, e6]
      have d1 : (n - 1) / 5 = n / 5 := by omega
      have d5 : (n - 5) / 5 = n / 5 - 1 := by omega
      have d6 : (n - 6) / 5 = n / 5 - 1 := by omega
      rw [en, e1b, e5b, e6b, d1, d5, d6]
      push_cast
      omega
    · have e1 : (n - 1) % 5 = 1 := by omega
      have e5 : (n - 5) % 5 = 2 := by omega
      have e6 : (n - 6) % 5 = 1 := by omega
      have en : b n = 7 * (n / 5) + 4 := by simp [hb, hr]
      have e1b : b (n - 1) = 7 * ((n - 1) / 5) + 1 := by simp [hb, e1]
      have e5b : b (n - 5) = 7 * ((n - 5) / 5) + 4 := by simp [hb, e5]
      have e6b : b (n - 6) = 7 * ((n - 6) / 5) + 1 := by simp [hb, e6]
      have d1 : (n - 1) / 5 = n / 5 := by omega
      have d5 : (n - 5) / 5 = n / 5 - 1 := by omega
      have d6 : (n - 6) / 5 = n / 5 - 1 := by omega
      rw [en, e1b, e5b, e6b, d1, d5, d6]
      push_cast
      omega
    · have e1 : (n - 1) % 5 = 2 := by omega
      have e5 : (n - 5) % 5 = 3 := by omega
      have e6 : (n - 6) % 5 = 2 := by omega
      have en : b n = 7 * (n / 5) + 5 := by simp [hb, hr]
      have e1b : b (n - 1) = 7 * ((n - 1) / 5) + 4 := by simp [hb, e1]
      have e5b : b (n - 5) = 7 * ((n - 5) / 5) + 5 := by simp [hb, e5]
      have e6b : b (n - 6) = 7 * ((n - 6) / 5) + 4 := by simp [hb, e6]
      have d1 : (n - 1) / 5 = n / 5 := by omega
      have d5 : (n - 5) / 5 = n / 5 - 1 := by omega
      have d6 : (n - 6) / 5 = n / 5 - 1 := by omega
      rw [en, e1b, e5b, e6b, d1, d5, d6]
      push_cast
      omega
    · have e1 : (n - 1) % 5 = 3 := by omega
      have e5 : (n - 5) % 5 = 4 := by omega
      have e6 : (n - 6) % 5 = 3 := by omega
      have en : b n = 7 * (n / 5) + 6 := by simp [hb, hr]
      have e1b : b (n - 1) = 7 * ((n - 1) / 5) + 5 := by simp [hb, e1]
      have e5b : b (n - 5) = 7 * ((n - 5) / 5) + 6 := by simp [hb, e5]
      have e6b : b (n - 6) = 7 * ((n - 6) / 5) + 5 := by simp [hb, e6]
      have d1 : (n - 1) / 5 = n / 5 := by omega
      have d5 : (n - 5) / 5 = n / 5 - 1 := by omega
      have d6 : (n - 6) / 5 = n / 5 - 1 := by omega
      rw [en, e1b, e5b, e6b, d1, d5, d6]
      push_cast
      omega
  have hogf0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    norm_num
  have hogf1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hogf0]
  have hogf2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hogf0, hogf1]
  have hogf3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hogf0, hogf1, hogf2]
  have hogf4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hogf0, hogf1, hogf2, hogf3]
  have hogf5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hogf0, hogf1, hogf2, hogf3, hogf4]
  have hogf : ∀ n : ℕ, SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
      (b n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : n < 6
      · interval_cases n <;> simp [hb, hogf0, hogf1, hogf2, hogf3, hogf4, hogf5]
      · have hn6ge : 6 ≤ n := by omega
        have hn_len : ([0, 1, 3, 1, 1, 1] : List ℤ).length ≤ n := by
          show 6 ≤ n
          omega
        have hd_len : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
          show 7 ≤ n + 1
          omega
        have hlag_raw := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1]
          [1, -1, 0, 0, 0, -1, 1] n hn_len hd_len
        have hlag : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
            SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
            SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
            SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          rw [hlag_raw]
          norm_num [Finset.sum_range_succ] <;> ring
        rw [hlag, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        have hrec := hbrec n hn6ge
        omega
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P13473320595365716781.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq,
    hnth n, A047314, P876396491960630630.a, hn1, hogf n]
