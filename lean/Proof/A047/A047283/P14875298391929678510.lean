import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047378(n+1)]` -/
theorem A047283.P14875298391929678510.correct : A047283.P14875298391929678510.Spec := by
  classical
  have hB0 : P17203923763404339811.a 0 = 0 := by
    unfold P17203923763404339811.a
    have h := SequenceMachineLib.rec_of_lt (n := 0) ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by norm_num)
    simpa using h
  have hB1 : P17203923763404339811.a 1 = 1 := by
    unfold P17203923763404339811.a
    have h := SequenceMachineLib.rec_of_lt (n := 1) ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by norm_num)
    simpa using h
  have hB2 : P17203923763404339811.a 2 = 3 := by
    unfold P17203923763404339811.a
    have h := SequenceMachineLib.rec_of_lt (n := 2) ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by norm_num)
    simpa using h
  have hB3 : P17203923763404339811.a 3 = 6 := by
    unfold P17203923763404339811.a
    have h := SequenceMachineLib.rec_of_lt (n := 3) ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by norm_num)
    simpa using h
  have hB4 : P17203923763404339811.a 4 = 7 := by
    unfold P17203923763404339811.a
    have h := SequenceMachineLib.rec_of_lt (n := 4) ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by norm_num)
    simpa using h
  have hB_rec : ∀ n, 5 ≤ n → P17203923763404339811.a n =
      P17203923763404339811.a (n - 1) + P17203923763404339811.a (n - 4) -
        P17203923763404339811.a (n - 5) := by
    intro n hn
    unfold P17203923763404339811.a
    have h := SequenceMachineLib.rec_of_le (n := n) ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [h1, h4, h5] using h
  have hC0 : A047378.P13086821730108616353.a 0 = 2 := by
    unfold A047378.P13086821730108616353.a
    have h := SequenceMachineLib.rec_of_lt (n := 0) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by norm_num)
    simpa using h
  have hC1 : A047378.P13086821730108616353.a 1 = 4 := by
    unfold A047378.P13086821730108616353.a
    have h := SequenceMachineLib.rec_of_lt (n := 1) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by norm_num)
    simpa using h
  have hC2 : A047378.P13086821730108616353.a 2 = 5 := by
    unfold A047378.P13086821730108616353.a
    have h := SequenceMachineLib.rec_of_lt (n := 2) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by norm_num)
    simpa using h
  have hC3 : A047378.P13086821730108616353.a 3 = 9 := by
    unfold A047378.P13086821730108616353.a
    have h := SequenceMachineLib.rec_of_lt (n := 3) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by norm_num)
    simpa using h
  have hC_rec : ∀ n, 4 ≤ n → A047378.P13086821730108616353.a n =
      A047378.P13086821730108616353.a (n - 1) +
        A047378.P13086821730108616353.a (n - 3) -
        A047378.P13086821730108616353.a (n - 4) := by
    intro n hn
    unfold A047378.P13086821730108616353.a
    have h := SequenceMachineLib.rec_of_le (n := n) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [h1, h3, h4] using h
  have hBshift : ∀ n, P17203923763404339811.a (n + 4) = P17203923763404339811.a n + 7 := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n IH
    by_cases hn : n = 0
    · subst hn
      simp [hB0, hB4]
    · have hrec := hB_rec (n + 4) (by omega)
      have e1 : n + 4 - 1 = n + 3 := by omega
      have e4 : n + 4 - 4 = n := by omega
      have e5 : n + 4 - 5 = n - 1 := by omega
      rw [e1, e4, e5] at hrec
      have hIH := IH (n - 1) (by omega)
      have e3 : n - 1 + 4 = n + 3 := by omega
      rw [e3] at hIH
      omega
  have hCshift : ∀ n, A047378.P13086821730108616353.a (n + 3) =
      A047378.P13086821730108616353.a n + 7 := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n IH
    by_cases hn : n = 0
    · subst hn
      simp [hC0, hC3]
    · have hrec := hC_rec (n + 3) (by omega)
      have e1 : n + 3 - 1 = n + 2 := by omega
      have e3 : n + 3 - 3 = n := by omega
      have e4 : n + 3 - 4 = n - 1 := by omega
      rw [e1, e3, e4] at hrec
      have hIH := IH (n - 1) (by omega)
      have e2 : n - 1 + 3 = n + 2 := by omega
      rw [e2] at hIH
      omega
  have hBformq : ∀ q r, P17203923763404339811.a (4 * q + r) =
      P17203923763404339811.a r + 7 * (q : ℤ) := by
    intro q r
    induction q with
    | zero => simp
    | succ q IH =>
      have e : 4 * (q + 1) + r = (4 * q + r) + 4 := by ring
      rw [e, hBshift (4 * q + r), IH]
      push_cast
      ring
  have hCformq : ∀ q r, A047378.P13086821730108616353.a (3 * q + r) =
      A047378.P13086821730108616353.a r + 7 * (q : ℤ) := by
    intro q r
    induction q with
    | zero => simp
    | succ q IH =>
      have e : 3 * (q + 1) + r = (3 * q + r) + 3 := by ring
      rw [e, hCshift (3 * q + r), IH]
      push_cast
      ring
  have hf1 : ∀ j, P14875298391929678510.f1 j =
      A047378.P13086821730108616353.a j := by
    intro j
    simp [P14875298391929678510.f1, A047378]
  have hChit : ∀ q r, P14875298391929678510.f1 (3 * q + r) =
      A047378.P13086821730108616353.a r + 7 * (q : ℤ) := by
    intro q r
    rw [hf1]
    exact hCformq q r
  have hp_iff : ∀ x : ℕ, (∀ j, P14875298391929678510.f1 j ≠ (x : ℤ)) ↔
      (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro hp
      have hhit : ∀ (r s : ℕ), A047378.P13086821730108616353.a r = (s : ℤ) →
          x % 7 = s → s < 7 → ∃ j, P14875298391929678510.f1 j = (x : ℤ) := by
        intro r s hrs hxs hs7
        refine ⟨3 * (x / 7) + r, ?_⟩
        rw [hChit, hrs]
        have hdm := Nat.div_add_mod x 7
        omega
      have hx7 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
          x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hx7 with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso
        obtain ⟨j, hj⟩ := hhit 0 2 (by simp [hC0]) h (by norm_num)
        exact hp j hj
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso
        obtain ⟨j, hj⟩ := hhit 1 4 (by simp [hC1]) h (by norm_num)
        exact hp j hj
      · exfalso
        obtain ⟨j, hj⟩ := hhit 2 5 (by simp [hC2]) h (by norm_num)
        exact hp j hj
      · exact Or.inr (Or.inr (Or.inr h))
    · intro hres j hj
      have hxmod : x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 := by
        rw [hf1] at hj
        have hjeq : j = 3 * (j / 3) + j % 3 := (Nat.div_add_mod j 3).symm
        rw [hjeq, hCformq] at hj
        have hr3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
          have hlt := Nat.mod_lt j (show 0 < 3 by norm_num)
          omega
        rcases hr3 with hr | hr | hr <;> rw [hr] at hj <;>
          simp only [hC0, hC1, hC2] at hj <;> omega
      rcases hres with h | h | h | h <;> omega
  have hcount_shift : ∀ m, Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨
        x % 7 = 3 ∨ x % 7 = 6) (m + 7) =
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 6) m + 4 := by
    intro m
    induction m with
    | zero => decide
    | succ m IH =>
      have e1 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨
            x % 7 = 6) (m + 1 + 7) =
          Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨
            x % 7 = 6) (m + 7) +
            (if ((m + 7) % 7 = 0 ∨ (m + 7) % 7 = 1 ∨ (m + 7) % 7 = 3 ∨
              (m + 7) % 7 = 6) then 1 else 0) := by
        rw [show m + 1 + 7 = (m + 7) + 1 by omega]
        exact Nat.count_succ _ _
      have e2 : Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨
            x % 7 = 6) (m + 1) =
          Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨
            x % 7 = 6) m +
            (if (m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 3 ∨ m % 7 = 6) then 1 else 0) := by
        exact Nat.count_succ _ _
      have hif : (if ((m + 7) % 7 = 0 ∨ (m + 7) % 7 = 1 ∨ (m + 7) % 7 = 3 ∨
              (m + 7) % 7 = 6) then (1 : ℕ) else 0) =
            (if (m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 3 ∨ m % 7 = 6) then 1 else 0) := by
        by_cases hm : (m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 3 ∨ m % 7 = 6)
        · have hm7 : ((m + 7) % 7 = 0 ∨ (m + 7) % 7 = 1 ∨ (m + 7) % 7 = 3 ∨
              (m + 7) % 7 = 6) := by omega
          simp [hm, hm7]
        · have hm7 : ¬ ((m + 7) % 7 = 0 ∨ (m + 7) % 7 = 1 ∨ (m + 7) % 7 = 3 ∨
              (m + 7) % 7 = 6) := by omega
          simp [hm, hm7]
      omega
  have hcount_form : ∀ q s, Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨
        x % 7 = 3 ∨ x % 7 = 6) (7 * q + s) =
      4 * q + Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨
        x % 7 = 3 ∨ x % 7 = 6) s := by
    intro q s
    induction q with
    | zero => simp
    | succ q IH =>
      rw [show 7 * (q + 1) + s = (7 * q + s) + 7 by ring, hcount_shift (7 * q + s), IH]
      ring
  have hfun : (fun x : ℕ => ∀ j, P14875298391929678510.f1 j ≠ (x : ℤ)) =
      (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 6) :=
    funext fun x => propext (hp_iff x)
  have hcount_eq : ∀ m, Nat.count (fun x : ℕ => ∀ j,
        P14875298391929678510.f1 j ≠ (x : ℤ)) m =
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 6) m := by
    intro m
    simp only [hfun]
  have hfinal : ∀ q r (b : ℕ), P17203923763404339811.a r = (b : ℤ) →
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 6) b = r →
      (b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 3 ∨ b % 7 = 6) → b < 7 →
      ((P14875298391929678510.a (4 * q + r) : ℤ) =
        A047283 ((4 * q + r) + 1)) := by
    intro q r b hBr hcountb hbQ hb7
    have hQval : ((7 * q + b) % 7 = 0 ∨ (7 * q + b) % 7 = 1 ∨
        (7 * q + b) % 7 = 3 ∨ (7 * q + b) % 7 = 6) := by omega
    have hP : ∀ j, P14875298391929678510.f1 j ≠ ((7 * q + b : ℕ) : ℤ) :=
      (hp_iff _).mpr hQval
    have hcount_pf : Nat.count (fun x : ℕ => ∀ j,
          P14875298391929678510.f1 j ≠ (x : ℤ)) (7 * q + b) = 4 * q + r := by
      rw [hcount_eq, hcount_form, hcountb]
    have hnth_eq : Nat.nth (fun x : ℕ => ∀ j,
          P14875298391929678510.f1 j ≠ (x : ℤ)) (4 * q + r) = 7 * q + b := by
      have h : Nat.nth (fun x : ℕ => ∀ j, P14875298391929678510.f1 j ≠ (x : ℤ))
          (Nat.count (fun x : ℕ => ∀ j, P14875298391929678510.f1 j ≠ (x : ℤ)) (7 * q + b)) =
          7 * q + b :=
        Nat.nth_count hP
      rw [hcount_pf] at h
      exact h
    have ha : P14875298391929678510.a (4 * q + r) = 7 * q + b := by
      unfold P14875298391929678510.a
      rw [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth_eq
    rw [ha]
    have ht : A047283 ((4 * q + r) + 1) =
        P17203923763404339811.a (4 * q + r) := by
      unfold A047283
      simp
    rw [ht, hBformq q r, hBr]
    push_cast
    ring
  intro n
  obtain ⟨q, r, hr_lt, hn⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  subst hn
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · exact hfinal q 0 0 (by simp [hB0]) (by decide) (by norm_num) (by norm_num)
  · exact hfinal q 1 1 (by simp [hB1]) (by decide) (by norm_num) (by norm_num)
  · exact hfinal q 2 3 (by simp [hB2]) (by decide) (by norm_num) (by norm_num)
  · exact hfinal q 3 6 (by simp [hB3]) (by decide) (by norm_num) (by norm_num)
