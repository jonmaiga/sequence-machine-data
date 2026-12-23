import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[A280193(n)+3]]+1` -/
theorem A047302.P675902663856306833.correct : A047302.P675902663856306833.Spec := by
  classical
  have hb_eq : ∀ k, A280193 k =
      SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] k := by
    intro k
    simp only [A280193, A280193.P18260406305001419357.a,
      SequenceMachineLib.memo_apply]
  have hb0 : SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] 1 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb_rec : ∀ k, 1 ≤ k →
      SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] (k + 2) =
        SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] k := by
    intro k hk
    have hlag := SequenceMachineLib.ogf_eq_lags [1, -1, 1] [1, 0, -1] (k + 2)
      (by show (3 : ℕ) ≤ k + 2; omega) (by show (3 : ℕ) ≤ k + 2 + 1; omega)
    rw [show ([1, 0, -1] : List ℤ).length - 1 = 2 from rfl] at hlag
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlag
    rw [show k + 2 - (0 + 1) = k + 1 by omega,
      show k + 2 - (1 + 1) = k by omega] at hlag
    simp at hlag
    linarith [hlag]
  have hb_even_succ : ∀ m,
      SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] (2 * m + 2) = 2 := by
    intro m
    induction m with
    | zero => exact hb2
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring,
        hb_rec (2 * m + 2) (by omega), ih]
  have hb_odd : ∀ m,
      SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] (2 * m + 1) = -1 := by
    intro m
    induction m with
    | zero => exact hb1
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring,
        hb_rec (2 * m + 1) (by omega), ih]
  have hf2_eq : ∀ j, P675902663856306833.f2 j = A280193 j + 3 := by
    intro j
    simp only [P675902663856306833.f2, SequenceMachineLib.memo_apply]
  have hf2_zero : P675902663856306833.f2 0 = 4 := by
    rw [hf2_eq 0, hb_eq, hb0]
    norm_num
  have hf2_odd : ∀ m, P675902663856306833.f2 (2 * m + 1) = 2 := by
    intro m
    rw [hf2_eq, hb_eq, hb_odd m]
    norm_num
  have hf2_even_succ : ∀ m, P675902663856306833.f2 (2 * m + 2) = 5 := by
    intro m
    rw [hf2_eq, hb_eq, hb_even_succ m]
    norm_num
  have hf1_succ : ∀ k, P675902663856306833.f1 (k + 1) =
      P675902663856306833.f1 k + P675902663856306833.f2 (k + 1) := by
    intro k
    simp only [P675902663856306833.f1, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have hf10 : P675902663856306833.f1 0 = 4 := by
    simp [P675902663856306833.f1, hf2_zero]
  have hf2_one : P675902663856306833.f2 1 = 2 := by
    simpa using hf2_odd 0
  have hf11 : P675902663856306833.f1 1 = 6 := by
    have h := hf1_succ 0
    simpa [hf10, hf2_one] using h
  have hf1_pair : ∀ m, P675902663856306833.f1 (2 * m) = 7 * (m : ℤ) + 4 ∧
      P675902663856306833.f1 (2 * m + 1) = 7 * (m : ℤ) + 6 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hf10
      · simpa using hf11
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P675902663856306833.f1 (2 * (m + 1)) =
          7 * ((m + 1 : ℕ) : ℤ) + 4 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, hf1_succ,
          show (2 * m + 1) + 1 = 2 * m + 2 by ring, ih1, hf2_even_succ]
        push_cast
        ring
      refine ⟨heven, ?_⟩
      rw [show 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 by ring, hf1_succ, heven,
        hf2_odd (m + 1)]
      push_cast
      ring
  have hp_iff : ∀ x : ℕ,
      (∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        apply h (2 * (x / 7))
        rw [(hf1_pair (x / 7)).1]
        have hnat : x = 7 * (x / 7) + 4 := by omega
        exact_mod_cast hnat.symm
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [(hf1_pair (x / 7)).2]
        have hnat : x = 7 * (x / 7) + 6 := by omega
        exact_mod_cast hnat.symm
    · intro h j hj
      have hpar : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hpar with hj_eq | hj_eq
      · rw [hj_eq, (hf1_pair (j / 2)).1] at hj
        exact h.1 (by omega)
      · rw [hj_eq, (hf1_pair (j / 2)).2] at hj
        exact h.2 (by omega)
  have hinf : {x : ℕ | ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k) ?_ ?_
    · intro a b hab
      have hab' : 7 * a = 7 * b := hab
      omega
    · intro k
      show ∀ j, P675902663856306833.f1 j ≠ ((7 * k : ℕ) : ℤ)
      rw [hp_iff]
      constructor <;> omega
  have hrange : Set.range (Nat.nth (fun x => ∀ j,
        P675902663856306833.f1 j ≠ (x : ℤ))) =
      {x : ℕ | ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)} :=
    Nat.range_nth_of_infinite hinf
  have count_nth_eq : ∀ k, Nat.count (fun x => ∀ j,
        P675902663856306833.f1 j ≠ (x : ℤ))
      (Nat.nth (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) k) = k := by
    intro k
    exact Nat.count_nth_of_infinite hinf k
  have nth_of_count : ∀ {k y : ℕ},
      (∀ j, P675902663856306833.f1 j ≠ (y : ℤ)) →
      Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) y = k →
      Nat.nth (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) k = y := by
    intro k y hy hcount
    have hmem : y ∈ Set.range (Nat.nth (fun x => ∀ j,
        P675902663856306833.f1 j ≠ (x : ℤ))) := by
      rw [hrange]
      exact hy
    obtain ⟨j, hj⟩ := hmem
    have hc := count_nth_eq j
    rw [hj, hcount] at hc
    subst hc
    exact hj
  have hind : ∀ x : ℕ,
      (if (∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) then 1 else 0) =
        (if x % 7 = 4 ∨ x % 7 = 6 then 0 else 1) := by
    intro x
    by_cases hx : ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)
    · rw [if_pos hx]
      have h := (hp_iff x).mp hx
      simp [h.1, h.2]
    · rw [if_neg hx]
      have hmod : x % 7 = 4 ∨ x % 7 = 6 := by
        by_contra hc
        apply hx
        apply (hp_iff x).mpr
        push_neg at hc
        exact hc
      simp [hmod]
  have hcount_add : ∀ m k : ℕ,
      Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) (m + k) =
        Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) m +
          ∑ i ∈ Finset.range k,
            (if ∀ j, P675902663856306833.f1 j ≠ (((m + i : ℕ)) : ℤ) then 1 else 0) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : m + (k + 1) = (m + k) + 1 := by omega
      rw [e, Nat.count_succ, ih, Finset.sum_range_succ, Nat.add_assoc]
  have hcount_shift7 : ∀ m,
      Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) (m + 7) =
        Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) m + 5 := by
    intro m
    rw [hcount_add m 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hind]
    have hm7 : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
        m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases hm7 with h | h | h | h | h | h | h <;> simp [Nat.add_mod, h] <;> omega
  have hcount_eq_sum : ∀ t,
      Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) t =
        ∑ i ∈ Finset.range t,
          (if ∀ j, P675902663856306833.f1 j ≠ ((i : ℕ) : ℤ) then 1 else 0) := by
    intro t
    have h := hcount_add 0 t
    simpa using h
  have hc0 : Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) 0 = 0 := by
    rw [hcount_eq_sum]
    simp
  have hc1 : Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) 1 = 1 := by
    rw [hcount_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hind]
    decide
  have hc2 : Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) 2 = 2 := by
    rw [hcount_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hind]
    decide
  have hc3 : Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) 3 = 3 := by
    rw [hcount_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hind]
    decide
  have hc5 : Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) 5 = 4 := by
    rw [hcount_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hind]
    decide
  have hind_period : ∀ q i : ℕ,
      (if (∀ j, P675902663856306833.f1 j ≠ (((7 * q + i : ℕ)) : ℤ)) then 1 else 0) =
        (if (∀ j, P675902663856306833.f1 j ≠ ((i : ℕ) : ℤ)) then 1 else 0) := by
    intro q i
    rw [hind, hind]
    have e : (7 * q + i) % 7 = i % 7 := by omega
    rw [e]
  have hcount_mul7 : ∀ q,
      Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) (7 * q) = 5 * q := by
    intro q
    induction q with
    | zero => simp [hc0]
    | succ q ih =>
      have e : 7 * (q + 1) = 7 * q + 7 := by ring
      rw [e, hcount_shift7 (7 * q), ih]
      omega
  have hcount_block : ∀ q t,
      Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) (7 * q + t) =
        5 * q + Nat.count (fun x => ∀ j, P675902663856306833.f1 j ≠ (x : ℤ)) t := by
    intro q t
    induction t with
    | zero => simp [hcount_mul7 q, hc0]
    | succ t ih =>
      have e1 : 7 * q + (t + 1) = (7 * q + t) + 1 := by ring
      rw [e1, Nat.count_succ, ih, Nat.count_succ, hind_period q t]
      omega
  have hnth0 : ∀ q, Nat.nth (fun x => ∀ j,
      P675902663856306833.f1 j ≠ (x : ℤ)) (5 * q) = 7 * q := by
    intro q
    apply nth_of_count
    · rw [hp_iff]
      constructor <;> omega
    · have h := hcount_block q 0
      simpa [hc0] using h
  have hnth1 : ∀ q, Nat.nth (fun x => ∀ j,
      P675902663856306833.f1 j ≠ (x : ℤ)) (5 * q + 1) = 7 * q + 1 := by
    intro q
    apply nth_of_count
    · rw [hp_iff]
      constructor <;> omega
    · have h := hcount_block q 1
      rw [hc1] at h
      exact h
  have hnth2 : ∀ q, Nat.nth (fun x => ∀ j,
      P675902663856306833.f1 j ≠ (x : ℤ)) (5 * q + 2) = 7 * q + 2 := by
    intro q
    apply nth_of_count
    · rw [hp_iff]
      constructor <;> omega
    · have h := hcount_block q 2
      rw [hc2] at h
      exact h
  have hnth3 : ∀ q, Nat.nth (fun x => ∀ j,
      P675902663856306833.f1 j ≠ (x : ℤ)) (5 * q + 3) = 7 * q + 3 := by
    intro q
    apply nth_of_count
    · rw [hp_iff]
      constructor <;> omega
    · have h := hcount_block q 3
      rw [hc3] at h
      exact h
  have hnth4 : ∀ q, Nat.nth (fun x => ∀ j,
      P675902663856306833.f1 j ≠ (x : ℤ)) (5 * q + 4) = 7 * q + 5 := by
    intro q
    apply nth_of_count
    · rw [hp_iff]
      constructor <;> omega
    · have h := hcount_block q 5
      rw [hc5] at h
      exact h
  have ha0f : ∀ q, P675902663856306833.a (5 * q) = 7 * q + 1 := by
    intro q
    simp only [P675902663856306833.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth0 q]
  have ha1f : ∀ q, P675902663856306833.a (5 * q + 1) = 7 * q + 2 := by
    intro q
    simp only [P675902663856306833.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth1 q]
  have ha2f : ∀ q, P675902663856306833.a (5 * q + 2) = 7 * q + 3 := by
    intro q
    simp only [P675902663856306833.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth2 q]
  have ha3f : ∀ q, P675902663856306833.a (5 * q + 3) = 7 * q + 4 := by
    intro q
    simp only [P675902663856306833.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth3 q]
  have ha4f : ∀ q, P675902663856306833.a (5 * q + 4) = 7 * q + 6 := by
    intro q
    simp only [P675902663856306833.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth4 q]
  have ha_val0 : (P675902663856306833.a 0 : ℤ) = 1 := by
    show ((P675902663856306833.a (5 * 0) : ℕ) : ℤ) = 1
    rw [ha0f]
    norm_num
  have ha_val1 : (P675902663856306833.a 1 : ℤ) = 2 := by
    show ((P675902663856306833.a (5 * 0 + 1) : ℕ) : ℤ) = 2
    rw [ha1f]
    norm_num
  have ha_val2 : (P675902663856306833.a 2 : ℤ) = 3 := by
    show ((P675902663856306833.a (5 * 0 + 2) : ℕ) : ℤ) = 3
    rw [ha2f]
    norm_num
  have ha_val3 : (P675902663856306833.a 3 : ℤ) = 4 := by
    show ((P675902663856306833.a (5 * 0 + 3) : ℕ) : ℤ) = 4
    rw [ha3f]
    norm_num
  have ha_val4 : (P675902663856306833.a 4 : ℤ) = 6 := by
    show ((P675902663856306833.a (5 * 0 + 4) : ℕ) : ℤ) = 6
    rw [ha4f]
    norm_num
  have ha_val5 : (P675902663856306833.a 5 : ℤ) = 8 := by
    show ((P675902663856306833.a (5 * 1) : ℕ) : ℤ) = 8
    rw [ha0f]
    norm_num
  have ha_rec : ∀ k, 6 ≤ k →
      (P675902663856306833.a k : ℤ) =
        (P675902663856306833.a (k - 1) : ℤ) +
          (P675902663856306833.a (k - 5) : ℤ) -
            (P675902663856306833.a (k - 6) : ℤ) := by
    intro k hk
    obtain ⟨q, r, hr, hkeq⟩ : ∃ q r, r < 5 ∧ k = 5 * q + r :=
      ⟨k / 5, k % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hrcases with hrr | hrr | hrr | hrr | hrr
    · subst hrr
      have hkq : 2 ≤ q := by omega
      rw [hkeq]
      simp only [add_zero]
      have e1 : 5 * q - 1 = 5 * (q - 1) + 4 := by omega
      have e2 : 5 * q - 5 = 5 * (q - 1) := by omega
      have e3 : 5 * q - 6 = 5 * (q - 2) + 4 := by omega
      rw [e1, e2, e3, ha0f q, ha4f (q - 1), ha0f (q - 1), ha4f (q - 2)]
      push_cast
      rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega,
        show ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 by omega]
      ring
    · subst hrr
      have hkq : 1 ≤ q := by omega
      rw [hkeq]
      have e1 : 5 * q + 1 - 1 = 5 * q := by omega
      have e2 : 5 * q + 1 - 5 = 5 * (q - 1) + 1 := by omega
      have e3 : 5 * q + 1 - 6 = 5 * (q - 1) := by omega
      rw [e1, e2, e3, ha1f q, ha0f q, ha1f (q - 1), ha0f (q - 1)]
      push_cast
      rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
      ring
    · subst hrr
      have hkq : 1 ≤ q := by omega
      rw [hkeq]
      have e1 : 5 * q + 2 - 1 = 5 * q + 1 := by omega
      have e2 : 5 * q + 2 - 5 = 5 * (q - 1) + 2 := by omega
      have e3 : 5 * q + 2 - 6 = 5 * (q - 1) + 1 := by omega
      rw [e1, e2, e3, ha2f q, ha1f q, ha2f (q - 1), ha1f (q - 1)]
      push_cast
      rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
      ring
    · subst hrr
      have hkq : 1 ≤ q := by omega
      rw [hkeq]
      have e1 : 5 * q + 3 - 1 = 5 * q + 2 := by omega
      have e2 : 5 * q + 3 - 5 = 5 * (q - 1) + 3 := by omega
      have e3 : 5 * q + 3 - 6 = 5 * (q - 1) + 2 := by omega
      rw [e1, e2, e3, ha3f q, ha2f q, ha3f (q - 1), ha2f (q - 1)]
      push_cast
      rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
      ring
    · subst hrr
      have hkq : 1 ≤ q := by omega
      rw [hkeq]
      have e1 : 5 * q + 4 - 1 = 5 * q + 3 := by omega
      have e2 : 5 * q + 4 - 5 = 5 * (q - 1) + 4 := by omega
      have e3 : 5 * q + 4 - 6 = 5 * (q - 1) + 3 := by omega
      rw [e1, e2, e3, ha4f q, ha3f q, ha4f (q - 1), ha3f (q - 1)]
      push_cast
      rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
      ring
  have hT0 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hT1 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hT0]
  have hT2 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hT0, hT1]
  have hT3 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hT0, hT1, hT2]
  have hT4 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hT0, hT1, hT2, hT3]
  have hT5 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hT0, hT1, hT2, hT3, hT4]
  have hT_rec : ∀ k, 6 ≤ k →
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] k =
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 1) +
          SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 5) -
            SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (k - 6) := by
    intro k hk
    have hlag := SequenceMachineLib.ogf_eq_lags [1, 1, 1, 1, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] k
      (by show (6 : ℕ) ≤ k; omega) (by show (7 : ℕ) ≤ k + 1; omega)
    rw [show ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 from rfl] at hlag
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlag
    rw [show k - (0 + 1) = k - 1 by omega,
      show k - (1 + 1) = k - 2 by omega,
      show k - (2 + 1) = k - 3 by omega,
      show k - (3 + 1) = k - 4 by omega,
      show k - (4 + 1) = k - 5 by omega,
      show k - (5 + 1) = k - 6 by omega] at hlag
    simp at hlag
    linarith [hlag]
  have htarget : ∀ n, A047302 (n + 1) =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047302, A047302.P12476542973897248559.a]
  have key : ∀ n, (P675902663856306833.a n : ℤ) =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 6
    · interval_cases n <;>
        simp [ha_val0, ha_val1, ha_val2, ha_val3, ha_val4, ha_val5,
          hT0, hT1, hT2, hT3, hT4, hT5]
    · have hn6 : 6 ≤ n := by omega
      rw [ha_rec n hn6, hT_rec n hn6, ih (n - 1) (by omega),
        ih (n - 5) (by omega), ih (n - 6) (by omega)]
  intro n
  rw [htarget n]
  exact key n
