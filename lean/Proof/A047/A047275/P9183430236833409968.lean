import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A017053(n), A047274(n+1)]` -/
theorem A047275.P9183430236833409968.correct : A047275.P9183430236833409968.Spec := by
  intro n
  classical
  have hmod_7j6 : ∀ x j : ℕ, x = 7 * j + 6 → x % 7 = 6 := by
    intro x j hx
    omega
  have hmod_7j : ∀ x j : ℕ, x = 7 * j → x % 7 = 0 := by
    intro x j hx
    omega
  have hmod_7j1 : ∀ x j : ℕ, x = 7 * j + 1 → x % 7 = 1 := by
    intro x j hx
    omega
  have hdiv0 : ∀ x : ℕ, x % 7 = 0 → x = 7 * (x / 7) := by
    intro x hx
    omega
  have hdiv1 : ∀ x : ℕ, x % 7 = 1 → x = 7 * (x / 7) + 1 := by
    intro x hx
    omega
  have hdiv6 : ∀ x : ℕ, x % 7 = 6 → x = 7 * (x / 7) + 6 := by
    intro x hx
    omega
  have hcontra : ∀ a : ℕ, (a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5) →
      (a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 6) → False := by
    intro a h1 h2
    omega
  have hgood_of_notbad : ∀ a : ℕ, ¬ (a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5) →
      a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 6 := by
    intro a ha
    omega
  have hdec3 : ∀ m : ℕ, ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := by
    intro m
    refine ⟨m / 3, ?_⟩
    omega
  have hdec2 : ∀ j : ℕ, ∃ k, j = 2 * k ∨ j = 2 * k + 1 := by
    intro j
    refine ⟨j / 2, ?_⟩
    omega
  have harith_bad : ∀ m : ℕ, (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →
      m - ((m + 4) / 7 + (m + 3) / 7 + (m + 2) / 7 + (m + 1) / 7) + 0 =
        (m + 1) - ((m + 1 + 4) / 7 + (m + 1 + 3) / 7 + (m + 1 + 2) / 7 + (m + 1 + 1) / 7) := by
    intro m hm
    omega
  have harith_good : ∀ m : ℕ, (m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 6) →
      m - ((m + 4) / 7 + (m + 3) / 7 + (m + 2) / 7 + (m + 1) / 7) + 1 =
        (m + 1) - ((m + 1 + 4) / 7 + (m + 1 + 3) / 7 + (m + 1 + 2) / 7 + (m + 1 + 1) / 7) := by
    intro m hm
    omega
  have hcount0arith : ∀ k : ℕ,
      7 * k - ((7 * k + 4) / 7 + (7 * k + 3) / 7 + (7 * k + 2) / 7 + (7 * k + 1) / 7) = 3 * k := by
    intro k
    omega
  have hcount1arith : ∀ k : ℕ,
      (7 * k + 1) - ((7 * k + 1 + 4) / 7 + (7 * k + 1 + 3) / 7 + (7 * k + 1 + 2) / 7 +
        (7 * k + 1 + 1) / 7) = 3 * k + 1 := by
    intro k
    omega
  have hcount2arith : ∀ k : ℕ,
      (7 * k + 6) - ((7 * k + 6 + 4) / 7 + (7 * k + 6 + 3) / 7 + (7 * k + 6 + 2) / 7 +
        (7 * k + 6 + 1) / 7) = 3 * k + 2 := by
    intro k
    omega
  have hB0 : A047274.P7752692210425031981.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := 0) (by simp)
    simpa [A047274.P7752692210425031981.a] using h
  have hBstep : ∀ n : ℕ, 1 ≤ n →
      A047274.P7752692210425031981.a n =
        7 * ((n : ℤ) + 1) - A047274.P7752692210425031981.a (n - 1) - 13 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := n) (by simpa using hn)
    simpa [A047274.P7752692210425031981.a, hlt] using h
  have hpair : ∀ k : ℕ,
      A047274.P7752692210425031981.a (2 * k) = 7 * (k : ℤ) ∧
        A047274.P7752692210425031981.a (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · have h := hBstep 1 (by norm_num)
        simpa [hB0] using h
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hEven : A047274.P7752692210425031981.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) := by
        have h := hBstep (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih2] at h
        have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, h]
        push_cast
        ring
      have hOdd : A047274.P7752692210425031981.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hBstep (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega] at h
        have hEven' : A047274.P7752692210425031981.a (2 * k + 2) =
            7 * ((k + 1 : ℕ) : ℤ) := by
          have e : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [← e]
          exact hEven
        rw [hEven'] at h
        have e2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [e2, h]
        push_cast
        ring
      exact ⟨hEven, hOdd⟩
  have hC0 : A047275.P5945346147382635457.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hC1 : A047275.P5945346147382635457.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hC2 : A047275.P5945346147382635457.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hC3 : A047275.P5945346147382635457.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047275.P5945346147382635457.a] using h
  have hCstep : ∀ n : ℕ, 4 ≤ n →
      A047275.P5945346147382635457.a n =
        A047275.P5945346147382635457.a (n - 1) +
          A047275.P5945346147382635457.a (n - 3) -
          A047275.P5945346147382635457.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 6, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [A047275.P5945346147382635457.a, h1, h2, h3] using h
  have hCshift : ∀ n : ℕ,
      A047275.P5945346147382635457.a (n + 3) =
        A047275.P5945346147382635457.a n + 7 := by
    intro n
    induction n with
    | zero => simp [hC0, hC3]
    | succ m ih =>
      have h := hCstep (m + 4) (by omega)
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
        show m + 4 - 4 = m by omega] at h
      rw [show m + 1 + 3 = m + 4 by omega, h, ih]
      ring
  have hCtriple : ∀ k : ℕ,
      A047275.P5945346147382635457.a (3 * k) = 7 * (k : ℤ) ∧
        A047275.P5945346147382635457.a (3 * k + 1) = 7 * (k : ℤ) + 1 ∧
        A047275.P5945346147382635457.a (3 * k + 2) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using hC0
      · simpa using hC1
      · simpa using hC2
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 1) = 3 * k + 3 by ring, hCshift (3 * k), ih0]
        push_cast; ring
      · rw [show 3 * (k + 1) + 1 = 3 * k + 1 + 3 by ring, hCshift (3 * k + 1), ih1]
        push_cast; ring
      · rw [show 3 * (k + 1) + 2 = 3 * k + 2 + 3 by ring, hCshift (3 * k + 2), ih2]
        push_cast; ring
  have hf1 : ∀ j : ℕ, A047275.P9183430236833409968.f1 j = 7 * (j : ℤ) + 6 := by
    intro j
    simp [A047275.P9183430236833409968.f1, A017053,
      A017053.P7458143650627556555.a, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j : ℕ, A047275.P9183430236833409968.f2 j =
      A047274.P7752692210425031981.a j := by
    intro j
    simp [A047275.P9183430236833409968.f2, A047274,
      SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ,
      ((∃ j, A047275.P9183430236833409968.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P9183430236833409968.f2 j = (x : ℤ)) ↔
        x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hxN : x = 7 * j + 6 := by exact_mod_cast hj.symm
        exact Or.inr (Or.inr (hmod_7j6 x j hxN))
      · rw [hf2 j] at hj
        obtain ⟨k, hk | hk⟩ := hdec2 j
        · rw [hk, (hpair k).1] at hj
          have hxN : x = 7 * k := by exact_mod_cast hj.symm
          exact Or.inl (hmod_7j x k hxN)
        · rw [hk, (hpair k).2] at hj
          have hxN : x = 7 * k + 1 := by exact_mod_cast hj.symm
          exact Or.inr (Or.inl (hmod_7j1 x k hxN))
    · intro h
      rcases h with h | h | h
      · right
        refine ⟨2 * (x / 7), ?_⟩
        rw [hf2 (2 * (x / 7)), (hpair (x / 7)).1]
        have hxN : x = 7 * (x / 7) := hdiv0 x h
        exact_mod_cast hxN.symm
      · right
        refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [hf2 (2 * (x / 7) + 1), (hpair (x / 7)).2]
        have hxN : x = 7 * (x / 7) + 1 := hdiv1 x h
        exact_mod_cast hxN.symm
      · left
        refine ⟨x / 7, ?_⟩
        rw [hf1 (x / 7)]
        have hxN : x = 7 * (x / 7) + 6 := hdiv6 x h
        exact_mod_cast hxN.symm
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => (∃ j, A047275.P9183430236833409968.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P9183430236833409968.f2 j = (x : ℤ)) m =
        m - ((m + 4) / 7 + (m + 3) / 7 + (m + 2) / 7 + (m + 1) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hbad : m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5
      · have hpm : ¬ ((∃ j, A047275.P9183430236833409968.f1 j = (m : ℤ)) ∨
            ∃ j, A047275.P9183430236833409968.f2 j = (m : ℤ)) :=
          fun hp => hcontra m hbad ((hp_iff m).mp hp)
        rw [if_neg hpm]
        exact harith_bad m hbad
      · have hgood : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 6 := hgood_of_notbad m hbad
        have hpm : (∃ j, A047275.P9183430236833409968.f1 j = (m : ℤ)) ∨
            ∃ j, A047275.P9183430236833409968.f2 j = (m : ℤ) :=
          (hp_iff m).mpr hgood
        rw [if_pos hpm]
        exact harith_good m hgood
  have hnth_of : ∀ T : ℕ,
      ((∃ j, A047275.P9183430236833409968.f1 j = (T : ℤ)) ∨
        ∃ j, A047275.P9183430236833409968.f2 j = (T : ℤ)) →
      Nat.count (fun x => (∃ j, A047275.P9183430236833409968.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P9183430236833409968.f2 j = (x : ℤ)) T = n →
      A047275.P9183430236833409968.a n = T := by
    intro T hpT hcountT
    have h := Nat.nth_count
      (p := fun x => (∃ j, A047275.P9183430236833409968.f1 j = (x : ℤ)) ∨
        ∃ j, A047275.P9183430236833409968.f2 j = (x : ℤ)) hpT
    rw [hcountT] at h
    simp only [A047275.P9183430236833409968.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact h
  obtain ⟨k, hk | hk | hk⟩ := hdec3 n
  · subst hk
    have ha : A047275.P9183430236833409968.a (3 * k) = 7 * k :=
      hnth_of (7 * k) ((hp_iff (7 * k)).mpr (Or.inl (hmod_7j (7 * k) k rfl)))
        (by rw [hcount]; exact hcount0arith k)
    rw [ha]
    simp only [A047275, Nat.add_sub_cancel]
    rw [(hCtriple k).1]
    push_cast
    ring
  · subst hk
    have ha : A047275.P9183430236833409968.a (3 * k + 1) = 7 * k + 1 :=
      hnth_of (7 * k + 1) ((hp_iff (7 * k + 1)).mpr (Or.inr (Or.inl (hmod_7j1 (7 * k + 1) k rfl))))
        (by rw [hcount]; exact hcount1arith k)
    rw [ha]
    simp only [A047275, Nat.add_sub_cancel]
    rw [(hCtriple k).2.1]
    push_cast
    ring
  · subst hk
    have ha : A047275.P9183430236833409968.a (3 * k + 2) = 7 * k + 6 :=
      hnth_of (7 * k + 6) ((hp_iff (7 * k + 6)).mpr (Or.inr (Or.inr (hmod_7j6 (7 * k + 6) k rfl))))
        (by rw [hcount]; exact hcount2arith k)
    rw [ha]
    simp only [A047275, Nat.add_sub_cancel]
    rw [(hCtriple k).2.2]
    push_cast
    ring
