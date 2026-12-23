import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[gcd(2, n)²]+n]` -/
theorem A047373.P11941800688503846225.correct : A047373.P11941800688503846225.Spec := by
  show ∀ n, (P11941800688503846225.a n : ℤ) = A047373 (n + 1)
  classical
  intro n
  have hf2_even : ∀ k : ℕ, P11941800688503846225.f2 (2 * k) = 4 := by
    intro k
    have hm : (2 * k) % 2 = 0 := by omega
    simp only [P11941800688503846225.f2, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec, hm]
    decide
  have hf2_odd : ∀ k : ℕ, P11941800688503846225.f2 (2 * k + 1) = 1 := by
    intro k
    have hm : (2 * k + 1) % 2 = 1 := by omega
    simp only [P11941800688503846225.f2, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec, hm]
    decide
  have hf1_succ : ∀ n : ℕ, P11941800688503846225.f1 (n + 1) =
      P11941800688503846225.f1 n + P11941800688503846225.f2 (n + 1) + 1 := by
    intro n
    simp only [P11941800688503846225.f1, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hf1_form : ∀ k : ℕ, P11941800688503846225.f1 (2 * k) = 7 * k + 4 ∧
      P11941800688503846225.f1 (2 * k + 1) = 7 * k + 6 := by
    intro k
    induction k with
    | zero =>
      have hf10 : P11941800688503846225.f1 0 = 4 := by
        have h20 : P11941800688503846225.f2 0 = 4 := by
          simpa using hf2_even 0
        simp only [P11941800688503846225.f1, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
        exact h20
      have hf11 : P11941800688503846225.f1 1 = 6 := by
        have hstep := hf1_succ 0
        have h21 : P11941800688503846225.f2 1 = 1 := by
          simpa using hf2_odd 0
        rw [hf10, h21] at hstep
        simpa using hstep
      exact ⟨by simpa using hf10, by simpa using hf11⟩
    | succ k ih =>
      try simp only [Nat.succ_eq_add_one]
      obtain ⟨ih0, ih1⟩ := ih
      have heq2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have hfirst : P11941800688503846225.f1 (2 * (k + 1)) = 7 * (k + 1) + 4 := by
        have h2 : P11941800688503846225.f2 ((2 * k + 1) + 1) = 4 := by
          have h := hf2_even (k + 1)
          rw [heq2] at h
          exact h
        rw [heq2, hf1_succ, ih1, h2]
        ring
      have hsecond : P11941800688503846225.f1 (2 * (k + 1) + 1) =
          7 * (k + 1) + 6 := by
        have heq : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by ring
        rw [heq, hf1_succ, hfirst, hf2_odd (k + 1)]
      exact ⟨hfirst, hsecond⟩
  have hp_iff : ∀ x : ℕ, (∀ j, P11941800688503846225.f1 j ≠ x) ↔
      x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
    intro x
    constructor
    · intro hx
      have hx7 : x % 7 < 7 := Nat.mod_lt _ (by norm_num)
      have hk : x = 7 * (x / 7) + x % 7 := by omega
      by_cases h4 : x % 7 = 4
      · exfalso
        apply hx (2 * (x / 7))
        rw [(hf1_form (x / 7)).1]
        omega
      by_cases h6 : x % 7 = 6
      · exfalso
        apply hx (2 * (x / 7) + 1)
        rw [(hf1_form (x / 7)).2]
        omega
      omega
    · intro hx j hj
      have hpar : (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1) := by
        have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hj2 with h | h
        · exact Or.inl ⟨j / 2, by omega⟩
        · exact Or.inr ⟨j / 2, by omega⟩
      rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hmod : (P11941800688503846225.f1 (2 * k)) % 7 = 4 := by
          rw [(hf1_form k).1]
          omega
        rw [hj] at hmod
        rcases hx with h | h | h | h | h <;> omega
      · have hmod : (P11941800688503846225.f1 (2 * k + 1)) % 7 = 6 := by
          rw [(hf1_form k).2]
          omega
        rw [hj] at hmod
        rcases hx with h | h | h | h | h <;> omega
  have hb0 : P12421009453321775014.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < [0, 1, 2, 3, 5].length by decide)]
    decide
  have hb1 : P12421009453321775014.a 1 = 1 := by
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 1 = 1
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < [0, 1, 2, 3, 5].length by decide)]
    decide
  have hb2 : P12421009453321775014.a 2 = 2 := by
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 2 = 2
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < [0, 1, 2, 3, 5].length by decide)]
    decide
  have hb3 : P12421009453321775014.a 3 = 3 := by
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 3 = 3
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < [0, 1, 2, 3, 5].length by decide)]
    decide
  have hb4 : P12421009453321775014.a 4 = 5 := by
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 4 = 5
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (4 : ℕ) < [0, 1, 2, 3, 5].length by decide)]
    decide
  have hb_add5 : ∀ m : ℕ, P12421009453321775014.a (m + 5) =
      P12421009453321775014.a m + 7 := by
    intro m
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (m + 5) =
      SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) m + 7
    have h := SequenceMachineLib.rec_of_le [0, 1, 2, 3, 5]
      (fun n a => a (n - 5) + 7)
      (show [0, 1, 2, 3, 5].length ≤ m + 5 from Nat.le_add_left 5 m)
    have hlt : m < m + 5 := by omega
    simp only [Nat.add_sub_cancel] at h
    rw [if_pos hlt] at h
    exact h
  have hb_form : ∀ q s : ℕ, s < 5 → P12421009453321775014.a (5 * q + s) =
      7 * q + (if s = 0 then 0 else if s = 1 then 1 else if s = 2 then 2
        else if s = 3 then 3 else 5) := by
    intro q
    induction q with
    | zero =>
      intro s hs
      interval_cases s <;> simp [hb0, hb1, hb2, hb3, hb4]
    | succ q ih =>
      try simp only [Nat.succ_eq_add_one]
      intro s hs
      have heq : 5 * (q + 1) + s = (5 * q + s) + 5 := by ring
      rw [heq, hb_add5, ih s hs]
      ring
  have hcount_zero : ∀ {p : ℕ → Prop} [DecidablePred p], Nat.count p 0 = 0 := by
    intro p _
    unfold Nat.count
    simp
  have hcount_succ : ∀ {p : ℕ → Prop} [DecidablePred p] (N : ℕ),
      Nat.count p (N + 1) = Nat.count p N + (if p N then 1 else 0) := by
    intro p _ N
    unfold Nat.count
    rw [List.range_succ, List.countP_append]
    by_cases h : p N <;> simp [h]
  have hcount_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q],
      (∀ x, p x ↔ q x) → ∀ N : ℕ, Nat.count p N = Nat.count q N := by
    intro p q _ _ hp N
    induction N with
    | zero =>
      rw [hcount_zero, hcount_zero]
    | succ N ih =>
      try simp only [Nat.succ_eq_add_one]
      rw [hcount_succ, hcount_succ, ih]
      by_cases h1 : p N
      · have h2 : q N := (hp N).mp h1
        simp [h1, h2]
      · have h2 : ¬ q N := fun hq => h1 ((hp N).mpr hq)
        simp [h1, h2]
  have hcount_lt : ∀ {p : ℕ → Prop} [DecidablePred p] {u v : ℕ},
      p u → u < v → Nat.count p u < Nat.count p v := by
    intro p _ u v hu huv
    have key : ∀ w : ℕ, u < w → Nat.count p u < Nat.count p w := by
      intro w
      induction w with
      | zero =>
        intro hw
        omega
      | succ w ih =>
        intro hw
        try simp only [Nat.succ_eq_add_one] at hw
        try simp only [Nat.succ_eq_add_one]
        rw [hcount_succ]
        by_cases heq : u = w
        · subst heq
          rw [if_pos hu]
          omega
        · have hw' : u < w := by omega
          have ihw := ih hw'
          by_cases hw2 : p w <;> simp [hw2] <;> omega
    exact key v huv
  have hcount_inj : ∀ {u v : ℕ},
      (∀ j, P11941800688503846225.f1 j ≠ u) →
      (∀ j, P11941800688503846225.f1 j ≠ v) →
      Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) u =
      Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) v → u = v := by
    intro u v hu hv hcount
    rcases lt_trichotomy u v with h | h | h
    · exfalso
      have hlt : Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) u <
          Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) v :=
        hcount_lt hu h
      omega
    · exact h
    · exfalso
      have hlt : Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) v <
          Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) u :=
        hcount_lt hv h
      omega
  have hcount_add_qp : ∀ m t : ℕ,
      Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
        x % 7 = 5) (m + t) =
      Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
        x % 7 = 5) m +
      Nat.count (fun k => (m + k) % 7 = 0 ∨ (m + k) % 7 = 1 ∨
        (m + k) % 7 = 2 ∨ (m + k) % 7 = 3 ∨ (m + k) % 7 = 5) t := by
    intro m t
    induction t with
    | zero =>
      simp [hcount_zero]
    | succ t ih =>
      try simp only [Nat.succ_eq_add_one]
      have heq : m + (t + 1) = (m + t) + 1 := by ring
      rw [heq, hcount_succ, ih, hcount_succ]
      ring
  have hcount_pq : ∀ N : ℕ,
      Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) N =
      Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
        x % 7 = 5) N := by
    intro N
    exact hcount_congr (fun x => hp_iff x) N
  have hcq0 : Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨
      x % 7 = 3 ∨ x % 7 = 5) 0 = 0 := by decide
  have hcq1 : Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨
      x % 7 = 3 ∨ x % 7 = 5) 1 = 1 := by decide
  have hcq2 : Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨
      x % 7 = 3 ∨ x % 7 = 5) 2 = 2 := by decide
  have hcq3 : Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨
      x % 7 = 3 ∨ x % 7 = 5) 3 = 3 := by decide
  have hcq5 : Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨
      x % 7 = 3 ∨ x % 7 = 5) 5 = 4 := by decide
  have hblock : ∀ m : ℕ, Nat.count (fun k => (m + k) % 7 = 0 ∨
      (m + k) % 7 = 1 ∨ (m + k) % 7 = 2 ∨ (m + k) % 7 = 3 ∨
      (m + k) % 7 = 5) 7 = 5 := by
    intro m
    have step_gen : ∀ r : ℕ, m % 7 = r →
        Nat.count (fun k => (m + k) % 7 = 0 ∨ (m + k) % 7 = 1 ∨
          (m + k) % 7 = 2 ∨ (m + k) % 7 = 3 ∨ (m + k) % 7 = 5) 7 =
        Nat.count (fun k => (r + k) % 7 = 0 ∨ (r + k) % 7 = 1 ∨
          (r + k) % 7 = 2 ∨ (r + k) % 7 = 3 ∨ (r + k) % 7 = 5) 7 := by
      intro r hr
      apply hcount_congr
      intro k
      have hmod : (m + k) % 7 = (r + k) % 7 := by omega
      rw [hmod]
    have hm7 : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
        m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
      have h := Nat.mod_lt m (show 0 < 7 by norm_num)
      omega
    rcases hm7 with hm | hm | hm | hm | hm | hm | hm <;>
      rw [step_gen _ hm] <;> decide
  have hcount_form : ∀ q t : ℕ,
      Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
        x % 7 = 5) (7 * q + t) =
      5 * q + Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨
        x % 7 = 3 ∨ x % 7 = 5) t := by
    intro q
    induction q with
    | zero =>
      intro t
      simp
    | succ q ih =>
      try simp only [Nat.succ_eq_add_one]
      intro t
      have heq : 7 * (q + 1) + t = (7 * q + t) + 7 := by ring
      rw [heq, hcount_add_qp, ih t, hblock]
      ring
  have hcount_res : ∀ s : ℕ, s < 5 →
      Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
        x % 7 = 5)
        (if s = 0 then 0 else if s = 1 then 1 else if s = 2 then 2
          else if s = 3 then 3 else 5) = s := by
    intro s hs
    interval_cases s <;> simp [hcq0, hcq1, hcq2, hcq3, hcq5]
  have hres_cases : ∀ s : ℕ,
      (if s = 0 then 0 else if s = 1 then 1 else if s = 2 then 2
        else if s = 3 then 3 else 5) = 0 ∨
      (if s = 0 then 0 else if s = 1 then 1 else if s = 2 then 2
        else if s = 3 then 3 else 5) = 1 ∨
      (if s = 0 then 0 else if s = 1 then 1 else if s = 2 then 2
        else if s = 3 then 3 else 5) = 2 ∨
      (if s = 0 then 0 else if s = 1 then 1 else if s = 2 then 2
        else if s = 3 then 3 else 5) = 3 ∨
      (if s = 0 then 0 else if s = 1 then 1 else if s = 2 then 2
        else if s = 3 then 3 else 5) = 5 := by
    intro s
    split_ifs <;> simp
  have hexists : ∀ m : ℕ, ∃ q s, s < 5 ∧ m = 5 * q + s := by
    intro m
    exact ⟨m / 5, m % 5, Nat.mod_lt _ (by norm_num), by omega⟩
  have hb_count : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P11941800688503846225.f1 j ≠ x)
        (P12421009453321775014.a m) = m := by
    intro m
    obtain ⟨q, s, hs, rfl⟩ := hexists m
    rw [hb_form q s hs, hcount_pq, hcount_form, hcount_res s hs]
  have hb_mem : ∀ m : ℕ,
      ∀ j, P11941800688503846225.f1 j ≠ P12421009453321775014.a m := by
    intro m
    obtain ⟨q, s, hs, rfl⟩ := hexists m
    rw [hb_form q s hs]
    rcases hres_cases s with hr | hr | hr | hr | hr <;> rw [hr] <;>
      apply (hp_iff _).mpr <;> omega
  have hinf : Set.Infinite
      {x | ∀ j, P11941800688503846225.f1 j ≠ x} := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k) ?_ ?_
    · intro a b hab
      have hab' : 7 * a = 7 * b := hab
      omega
    · intro k
      show ∀ j, P11941800688503846225.f1 j ≠ 7 * k
      apply (hp_iff _).mpr
      omega
  have hnth_mem : ∀ j, P11941800688503846225.f1 j ≠
      Nat.nth (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) n :=
    Nat.nth_mem_of_infinite hinf n
  have hnth_count : Nat.count
      (fun x => ∀ j, P11941800688503846225.f1 j ≠ x)
      (Nat.nth (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) n) = n :=
    Nat.count_nth_of_infinite hinf n
  have hnth_b : Nat.nth (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) n =
      P12421009453321775014.a n :=
    hcount_inj hnth_mem (hb_mem n) (by rw [hnth_count, hb_count n])
  have ha_nth : P11941800688503846225.a n =
      Nat.nth (fun x => ∀ j, P11941800688503846225.f1 j ≠ x) n := by
    simp only [P11941800688503846225.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq] <;> congr
  have hnat : P11941800688503846225.a n = P12421009453321775014.a n := by
    rw [ha_nth]
    exact hnth_b
  have hA : A047373 (n + 1) = (P12421009453321775014.a n : ℤ) := rfl
  rw [hA]
  exact_mod_cast hnat
