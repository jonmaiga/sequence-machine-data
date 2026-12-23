import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[gcd(3, ∑[n+1])]-2]` -/
theorem A047344.P7832661192047690879.correct : A047344.P7832661192047690879.Spec := by
  classical
  set B : ℕ → ℕ := fun n => 7 * (n / 4) + n % 4 + (n % 4) / 2 with hBdef
  have hBapply : ∀ n, B n = 7 * (n / 4) + n % 4 + (n % 4) / 2 := fun n => rfl
  have hb0 : P8669376299546858076.a 0 = 0 := by
    simp only [P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 1, 3, 4, 7] : List ℤ).length by simp)]
    rfl
  have hb1 : P8669376299546858076.a 1 = 1 := by
    simp only [P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 1, 3, 4, 7] : List ℤ).length by simp)]
    rfl
  have hb2 : P8669376299546858076.a 2 = 3 := by
    simp only [P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([0, 1, 3, 4, 7] : List ℤ).length by simp)]
    rfl
  have hb3 : P8669376299546858076.a 3 = 4 := by
    simp only [P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([0, 1, 3, 4, 7] : List ℤ).length by simp)]
    rfl
  have hb4 : P8669376299546858076.a 4 = 7 := by
    simp only [P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (4 : ℕ) < ([0, 1, 3, 4, 7] : List ℤ).length by simp)]
    rfl
  have hb_rec : ∀ n, 5 ≤ n → P8669376299546858076.a n =
      P8669376299546858076.a (n - 1) + P8669376299546858076.a (n - 4) -
        P8669376299546858076.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 3, 4, 7] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 4 < n := by omega
    have h3 : n - 5 < n := by omega
    simp only [P8669376299546858076.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h2, h3]
  have hb_formula : ∀ n, P8669376299546858076.a n = ((B n : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
          simp only [hb0, hb1, hb2, hb3, hb4, hBapply] <;> norm_num
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        rw [hb_rec n hn5, ih1, ih4, ih5]
        simp only [hBapply]
        push_cast
        omega
  have hf3 : ∀ n, P7832661192047690879.f3 n = n + 1 := by
    intro n
    simp [P7832661192047690879.f3]
  have hTmod3 : ∀ n,
      ((∑ j ∈ Finset.range (n + 1), P7832661192047690879.f3 j) % 3 =
        if n % 3 = 0 then 1 else 0) ∧
      ((∑ j ∈ Finset.range ((n + 1) + 1), P7832661192047690879.f3 j) % 3 =
        if (n + 1) % 3 = 0 then 1 else 0) ∧
      ((∑ j ∈ Finset.range ((n + 2) + 1), P7832661192047690879.f3 j) % 3 =
        if (n + 2) % 3 = 0 then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [Finset.sum_range_succ, hf3]
    | succ n ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      refine ⟨h1, h2, ?_⟩
      show (∑ j ∈ Finset.range (n + 3 + 1), P7832661192047690879.f3 j) % 3 =
        if (n + 3) % 3 = 0 then 1 else 0
      have h2' : (∑ j ∈ Finset.range (n + 3), P7832661192047690879.f3 j) % 3 =
          if (n + 2) % 3 = 0 then 1 else 0 := h2
      have hsum : (∑ j ∈ Finset.range (n + 3 + 1), P7832661192047690879.f3 j) =
          (∑ j ∈ Finset.range (n + 3), P7832661192047690879.f3 j) +
            P7832661192047690879.f3 (n + 3) := by
        rw [Finset.sum_range_succ]
      rw [hsum, hf3 (n + 3)]
      have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hr with hr | hr | hr
      · have e2 : (n + 2) % 3 = 2 := by omega
        have e3 : (n + 3) % 3 = 0 := by omega
        simp [e2, e3] at h2' ⊢
        omega
      · have e2 : (n + 2) % 3 = 0 := by omega
        have e3 : (n + 3) % 3 = 1 := by omega
        simp [e2, e3] at h2' ⊢
        omega
      · have e2 : (n + 2) % 3 = 1 := by omega
        have e3 : (n + 3) % 3 = 2 := by omega
        simp [e2, e3] at h2' ⊢
        omega
  have hTmod : ∀ n, (∑ j ∈ Finset.range (n + 1), P7832661192047690879.f3 j) % 3 =
      if n % 3 = 0 then 1 else 0 := fun n => (hTmod3 n).1
  have hf2 : ∀ n, P7832661192047690879.f2 n = if n % 3 = 0 then 1 else 3 := by
    intro n
    have hmod := hTmod n
    simp only [P7832661192047690879.f2, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec]
    by_cases hn : n % 3 = 0
    · rw [if_pos hn] at hmod ⊢
      rw [hmod]; decide
    · rw [if_neg hn] at hmod ⊢
      rw [hmod]; decide
  have hfG : ∀ n, (∑ j ∈ Finset.range (n + 1), P7832661192047690879.f2 j) =
      7 * (n / 3) + 3 * (n % 3) + 1 := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ, hf2]
    | succ n ih =>
      have hsum : (∑ j ∈ Finset.range (n + 1 + 1), P7832661192047690879.f2 j) =
          (∑ j ∈ Finset.range (n + 1), P7832661192047690879.f2 j) +
            P7832661192047690879.f2 (n + 1) := by
        rw [Finset.sum_range_succ]
      rw [hsum, ih, hf2 (n + 1)]
      by_cases hn : (n + 1) % 3 = 0 <;> simp [hn] <;> omega
  have hf1 : ∀ n, P7832661192047690879.f1 n =
      ((7 * (n / 3) + 3 * (n % 3) + 1 : ℕ) : ℤ) - 2 := by
    intro n
    simp only [P7832661192047690879.f1, SequenceMachineLib.memo_apply]
    rw [hfG n]
  have hhit : ∀ x : ℕ, x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 →
      ∃ j, P7832661192047690879.f1 j = (x : ℤ) := by
    intro x hx
    rcases hx with hx | hx | hx
    · refine ⟨3 * (x / 7) + 1, ?_⟩
      rw [hf1]
      have e : 7 * ((3 * (x / 7) + 1) / 3) + 3 * ((3 * (x / 7) + 1) % 3) + 1 = x + 2 := by
        omega
      rw [e]
      push_cast
      omega
    · refine ⟨3 * (x / 7) + 2, ?_⟩
      rw [hf1]
      have e : 7 * ((3 * (x / 7) + 2) / 3) + 3 * ((3 * (x / 7) + 2) % 3) + 1 = x + 2 := by
        omega
      rw [e]
      push_cast
      omega
    · refine ⟨3 * (x / 7) + 3, ?_⟩
      rw [hf1]
      have e : 7 * ((3 * (x / 7) + 3) / 3) + 3 * ((3 * (x / 7) + 3) % 3) + 1 = x + 2 := by
        omega
      rw [e]
      push_cast
      omega
  have hp_iff : ∀ x : ℕ, (∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro h
      have hne2 : x % 7 ≠ 2 := by
        intro hh
        obtain ⟨j, hj⟩ := hhit x (Or.inl hh)
        exact h j hj
      have hne5 : x % 7 ≠ 5 := by
        intro hh
        obtain ⟨j, hj⟩ := hhit x (Or.inr (Or.inl hh))
        exact h j hj
      have hne6 : x % 7 ≠ 6 := by
        intro hh
        obtain ⟨j, hj⟩ := hhit x (Or.inr (Or.inr hh))
        exact h j hj
      have hlt : x % 7 < 7 := by omega
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      push_cast at hj
      rcases hx with hx | hx | hx | hx <;> omega
  have hBmod7 : ∀ n, B n % 7 = (n % 4 + (n % 4) / 2) % 7 := by
    intro n
    have hEq : B n = (n % 4 + (n % 4) / 2) + 7 * (n / 4) := by
      simp only [hBapply]
      ring
    rw [hEq, Nat.add_mul_mod_self_left]
  have hpB : ∀ n, ∀ j, P7832661192047690879.f1 j ≠ ((B n : ℕ) : ℤ) := by
    intro n
    rw [hp_iff, hBmod7 n]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide
  have hcountB : ∀ n,
      Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) (B n) = n := by
    intro n
    induction n with
    | zero => simp [hBapply, Nat.count_eq_card_filter_range]
    | succ n ih =>
      have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      have hpBn : (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) (B n) := hpB n
      rcases hr with hr | hr | hr | hr
      · have hBeq : B (n + 1) = B n + 1 := by
          simp only [hBapply]
          omega
        rw [hBeq, Nat.count_succ, if_pos hpBn, ih]
      · have hnot : ¬ (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) (B n + 1) := by
          intro hh
          have hh2 := (hp_iff (B n + 1)).mp hh
          have hres : (B n + 1) % 7 = 2 := by
            simp only [hBapply]
            omega
          omega
        have hBeq : B (n + 1) = (B n + 1) + 1 := by
          simp only [hBapply]
          omega
        rw [hBeq, Nat.count_succ, Nat.count_succ, if_neg hnot, if_pos hpBn, ih]
      · have hBeq : B (n + 1) = B n + 1 := by
          simp only [hBapply]
          omega
        rw [hBeq, Nat.count_succ, if_pos hpBn, ih]
      · have hnot1 : ¬ (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) (B n + 1) := by
          intro hh
          have hh2 := (hp_iff (B n + 1)).mp hh
          have hres : (B n + 1) % 7 = 5 := by
            simp only [hBapply]
            omega
          omega
        have hnot2 : ¬ (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) (B n + 1 + 1) := by
          intro hh
          have hh2 := (hp_iff (B n + 1 + 1)).mp hh
          have hres : (B n + 1 + 1) % 7 = 6 := by
            simp only [hBapply]
            omega
          omega
        have hBeq : B (n + 1) = (B n + 1 + 1) + 1 := by
          simp only [hBapply]
          omega
        rw [hBeq, Nat.count_succ, Nat.count_succ, Nat.count_succ,
          if_neg hnot2, if_neg hnot1, if_pos hpBn, ih]
  have hinf : {x : ℕ | ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)}.Infinite := by
    have hsub : Set.range (fun k : ℕ => 7 * k) ⊆
        {x : ℕ | ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)} := by
      rintro x ⟨k, rfl⟩
      show ∀ j, P7832661192047690879.f1 j ≠ ((7 * k : ℕ) : ℤ)
      rw [hp_iff]
      left
      omega
    have hinj : Function.Injective (fun k : ℕ => 7 * k) := by
      intro a b hab
      have hab' : 7 * a = 7 * b := hab
      omega
    exact (Set.infinite_range_of_injective hinj).mono hsub
  have hcount_mono : ∀ {a b : ℕ}, a ≤ b →
      Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) a ≤
        Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) b := by
    intro a b hab
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hcount_inj : ∀ {a b : ℕ},
      (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) a →
      (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) b →
      Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) a =
        Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exfalso
      have h1 : Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) (a + 1) ≤
          Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) b :=
        hcount_mono (by omega)
      rw [Nat.count_succ, if_pos ha] at h1
      omega
    · exact heq
    · exfalso
      have h1 : Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) (b + 1) ≤
          Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) a :=
        hcount_mono (by omega)
      rw [Nat.count_succ, if_pos hb] at h1
      omega
  have hnth_count : ∀ {m : ℕ},
      (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) m →
      Nat.nth (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) m) = m := by
    intro m hm
    apply hcount_inj
    · exact Nat.nth_mem_of_infinite hinf _
    · exact hm
    · rw [Nat.count_nth_of_infinite hinf]
  have hnat_nth : ∀ n,
      Nat.nth (fun x : ℕ => ∀ j, P7832661192047690879.f1 j ≠ (x : ℤ)) n = B n := by
    intro n
    have h := hnth_count (m := B n) (hpB n)
    rw [hcountB n] at h
    exact h
  intro n
  have hA : A047344 (n + 1) = P8669376299546858076.a n := rfl
  rw [hA, hb_formula n]
  simp only [P7832661192047690879.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnat_nth n]
