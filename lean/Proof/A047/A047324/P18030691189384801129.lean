import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047343(n+1)]` -/
theorem A047324.P18030691189384801129.correct : A047324.P18030691189384801129.Spec := by
  classical
  have hb_rec : ∀ n, 4 ≤ n →
      A047343.P17643466756452464864.a n =
        A047343.P17643466756452464864.a (n - 1) +
        A047343.P17643466756452464864.a (n - 3) -
        A047343.P17643466756452464864.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (seeds := ([1, 3, 4, 8] : List ℤ))
      (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simp; omega)
    simp only [A047343.P17643466756452464864.a] at h ⊢
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hc_rec : ∀ n, 5 ≤ n →
      A047324.P9945342899433440755.a n =
        A047324.P9945342899433440755.a (n - 1) +
        A047324.P9945342899433440755.a (n - 4) -
        A047324.P9945342899433440755.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (seeds := ([0, 2, 5, 6, 7] : List ℤ))
      (step := fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simp; omega)
    simp only [A047324.P9945342899433440755.a] at h ⊢
    rw [h]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hB : ∀ n, A047343.P17643466756452464864.a n =
      ((7 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 4) : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;>
        norm_num [A047343.P17643466756452464864.a, SequenceMachineLib.rec_of_lt]
    · have hn4 : 4 ≤ n := by omega
      rw [hb_rec n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr
      · have ⟨h1, h2, h3, h4, h5, h6⟩ :
            (n - 1) / 3 = n / 3 - 1 ∧ (n - 3) / 3 = n / 3 - 1 ∧ (n - 4) / 3 = n / 3 - 2 ∧
            (n - 1) % 3 = 2 ∧ (n - 3) % 3 = 0 ∧ (n - 4) % 3 = 2 := by omega
        simp [hr, h4, h5, h6] <;> omega
      · have ⟨h1, h2, h3, h4, h5, h6⟩ :
            (n - 1) / 3 = n / 3 ∧ (n - 3) / 3 = n / 3 - 1 ∧ (n - 4) / 3 = n / 3 - 1 ∧
            (n - 1) % 3 = 0 ∧ (n - 3) % 3 = 1 ∧ (n - 4) % 3 = 0 := by omega
        simp [hr, h4, h5, h6] <;> omega
      · have ⟨h1, h2, h3, h4, h5, h6⟩ :
            (n - 1) / 3 = n / 3 ∧ (n - 3) / 3 = n / 3 - 1 ∧ (n - 4) / 3 = n / 3 - 1 ∧
            (n - 1) % 3 = 1 ∧ (n - 3) % 3 = 2 ∧ (n - 4) % 3 = 1 := by omega
        simp [hr, h4, h5, h6] <;> omega
  have hC : ∀ n, A047324.P9945342899433440755.a n =
      ((7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6) : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;>
        norm_num [A047324.P9945342899433440755.a, SequenceMachineLib.rec_of_lt]
    · have hn5 : 5 ≤ n := by omega
      rw [hc_rec n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
      · have ⟨h1, h2, h3, h4, h5, h6⟩ :
            (n - 1) / 4 = n / 4 - 1 ∧ (n - 4) / 4 = n / 4 - 1 ∧ (n - 5) / 4 = n / 4 - 2 ∧
            (n - 1) % 4 = 3 ∧ (n - 4) % 4 = 0 ∧ (n - 5) % 4 = 3 := by omega
        simp [hr, h4, h5, h6] <;> omega
      · have ⟨h1, h2, h3, h4, h5, h6⟩ :
            (n - 1) / 4 = n / 4 ∧ (n - 4) / 4 = n / 4 - 1 ∧ (n - 5) / 4 = n / 4 - 1 ∧
            (n - 1) % 4 = 0 ∧ (n - 4) % 4 = 1 ∧ (n - 5) % 4 = 0 := by omega
        simp [hr, h4, h5, h6] <;> omega
      · have ⟨h1, h2, h3, h4, h5, h6⟩ :
            (n - 1) / 4 = n / 4 ∧ (n - 4) / 4 = n / 4 - 1 ∧ (n - 5) / 4 = n / 4 - 1 ∧
            (n - 1) % 4 = 1 ∧ (n - 4) % 4 = 2 ∧ (n - 5) % 4 = 1 := by omega
        simp [hr, h4, h5, h6] <;> omega
      · have ⟨h1, h2, h3, h4, h5, h6⟩ :
            (n - 1) / 4 = n / 4 ∧ (n - 4) / 4 = n / 4 - 1 ∧ (n - 5) / 4 = n / 4 - 1 ∧
            (n - 1) % 4 = 2 ∧ (n - 4) % 4 = 3 ∧ (n - 5) % 4 = 2 := by omega
        simp [hr, h4, h5, h6] <;> omega
  have hfj : ∀ j, A047324.P18030691189384801129.f1 j =
      ((7 * (j / 3) + (if j % 3 = 0 then 1 else if j % 3 = 1 then 3 else 4) : ℕ) : ℤ) := by
    intro j
    simp only [A047324.P18030691189384801129.f1, SequenceMachineLib.memo_apply,
      A047343, Nat.add_sub_cancel]
    exact hB j
  have hp_char : ∀ x : ℕ,
      (∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ)) ↔
        x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    have hex : ∀ y : ℕ, y % 7 = 1 ∨ y % 7 = 3 ∨ y % 7 = 4 →
        ∃ j, A047324.P18030691189384801129.f1 j = (y : ℤ) := by
      intro y hy
      rcases hy with hy | hy | hy
      · refine ⟨3 * (y / 7), ?_⟩
        have hd : (3 * (y / 7)) / 3 = y / 7 := by omega
        have hm : (3 * (y / 7)) % 3 = 0 := by omega
        rw [hfj]
        simp [hd, hm]
        exact_mod_cast (by omega : 7 * (y / 7) + 1 = y)
      · refine ⟨3 * (y / 7) + 1, ?_⟩
        have hd : (3 * (y / 7) + 1) / 3 = y / 7 := by omega
        have hm : (3 * (y / 7) + 1) % 3 = 1 := by omega
        rw [hfj]
        simp [hd, hm]
        exact_mod_cast (by omega : 7 * (y / 7) + 3 = y)
      · refine ⟨3 * (y / 7) + 2, ?_⟩
        have hd : (3 * (y / 7) + 2) / 3 = y / 7 := by omega
        have hm : (3 * (y / 7) + 2) % 3 = 2 := by omega
        rw [hfj]
        simp [hd, hm]
        exact_mod_cast (by omega : 7 * (y / 7) + 4 = y)
    constructor
    · intro hx
      have hx7 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hx7 with h | h | h | h | h | h | h
      · exact Or.inl h
      · exfalso
        obtain ⟨j, hj⟩ := hex x (Or.inl h)
        exact hx j hj
      · exact Or.inr (Or.inl h)
      · exfalso
        obtain ⟨j, hj⟩ := hex x (Or.inr (Or.inl h))
        exact hx j hj
      · exfalso
        obtain ⟨j, hj⟩ := hex x (Or.inr (Or.inr h))
        exact hx j hj
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · intro hx j hj
      rw [hfj j] at hj
      have hnat : 7 * (j / 3) + (if j % 3 = 0 then 1 else if j % 3 = 1 then 3 else 4) = x := by
        exact_mod_cast hj
      rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with hj3 | hj3 | hj3 <;>
        rcases hx with hx7 | hx7 | hx7 | hx7 <;> simp [hj3] at hnat <;> omega
  have hp_of_mod : ∀ x : ℕ, x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 →
      ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ) :=
    fun x hx => (hp_char x).2 hx
  have hMres : ∀ n,
      (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) % 7 = 0 ∨
      (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) % 7 = 2 ∨
      (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) % 7 = 5 ∨
      (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) % 7 = 6 := by
    intro n
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
      simp [h] <;> omega
  have hMinj : Function.Injective
      (fun n => 7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) := by
    intro a b hab
    have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases ha4 with ha | ha | ha | ha <;> rcases hb4 with hb | hb | hb | hb <;>
      simp [ha, hb] at hab <;> omega
  have hpM : ∀ n, ∀ j, A047324.P18030691189384801129.f1 j ≠
      (((7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) : ℕ) : ℤ) :=
    fun n => (hp_char _).2 (hMres n)
  have hinf : {x : ℕ | ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ)}.Infinite :=
    Set.infinite_of_injective_forall_mem hMinj (fun n => (hp_char _).2 (hMres n))
  have hcount : ∀ n, Nat.count
      (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
      (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
      · have hMn : (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) =
            7 * (n / 4) := by simp [hr]
        have hMnext : (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            7 * (n / 4) + 2 := by
          have h1 : (n + 1) / 4 = n / 4 := by omega
          have h2 : (n + 1) % 4 = 1 := by omega
          simp [h1, h2]
        have ht : ∀ j, A047324.P18030691189384801129.f1 j ≠ (((7 * (n / 4)) : ℕ) : ℤ) :=
          hp_of_mod _ (Or.inl (by omega))
        have hf : ¬ ∀ j, A047324.P18030691189384801129.f1 j ≠ (((7 * (n / 4) + 1) : ℕ) : ℤ) := by
          intro hbad
          have hres := (hp_char _).1 hbad
          have hmod : (7 * (n / 4) + 1) % 7 = 1 := by omega
          rcases hres with h | h | h | h <;> omega
        have hstep : Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) + 1 := by
          rw [hMnext, hMn, show 7 * (n / 4) + 2 = (7 * (n / 4) + 1) + 1 by ring,
            Nat.count_succ, Nat.count_succ, if_pos ht, if_neg hf]
        rw [hstep, ih]
      · have hMn : (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) =
            7 * (n / 4) + 2 := by simp [hr]
        have hMnext : (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            7 * (n / 4) + 5 := by
          have h1 : (n + 1) / 4 = n / 4 := by omega
          have h2 : (n + 1) % 4 = 2 := by omega
          simp [h1, h2]
        have ht : ∀ j, A047324.P18030691189384801129.f1 j ≠ (((7 * (n / 4) + 2) : ℕ) : ℤ) :=
          hp_of_mod _ (Or.inr (Or.inl (by omega)))
        have hf3 : ¬ ∀ j, A047324.P18030691189384801129.f1 j ≠ (((7 * (n / 4) + 2 + 1) : ℕ) : ℤ) := by
          intro hbad
          have hres := (hp_char _).1 hbad
          have hmod : (7 * (n / 4) + 2 + 1) % 7 = 3 := by omega
          rcases hres with h | h | h | h <;> omega
        have hf4 : ¬ ∀ j, A047324.P18030691189384801129.f1 j ≠ (((7 * (n / 4) + 2 + 1 + 1) : ℕ) : ℤ) := by
          intro hbad
          have hres := (hp_char _).1 hbad
          have hmod : (7 * (n / 4) + 2 + 1 + 1) % 7 = 4 := by omega
          rcases hres with h | h | h | h <;> omega
        have hstep : Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) + 1 := by
          rw [hMnext, hMn, show 7 * (n / 4) + 5 = ((7 * (n / 4) + 2) + 1 + 1) + 1 by ring,
            Nat.count_succ, Nat.count_succ, Nat.count_succ, if_pos ht, if_neg hf3, if_neg hf4]
        rw [hstep, ih]
      · have hMn : (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) =
            7 * (n / 4) + 5 := by simp [hr]
        have hMnext : (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            7 * (n / 4) + 6 := by
          have h1 : (n + 1) / 4 = n / 4 := by omega
          have h2 : (n + 1) % 4 = 3 := by omega
          simp [h1, h2]
        have ht : ∀ j, A047324.P18030691189384801129.f1 j ≠ (((7 * (n / 4) + 5) : ℕ) : ℤ) :=
          hp_of_mod _ (Or.inr (Or.inr (Or.inl (by omega))))
        have hstep : Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) + 1 := by
          rw [hMnext, hMn, show 7 * (n / 4) + 6 = (7 * (n / 4) + 5) + 1 by ring,
            Nat.count_succ, if_pos ht]
        rw [hstep, ih]
      · have hMn : (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) =
            7 * (n / 4) + 6 := by simp [hr]
        have hMnext : (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            7 * (n / 4 + 1) := by
          have h1 : (n + 1) / 4 = n / 4 + 1 := by omega
          have h2 : (n + 1) % 4 = 0 := by omega
          simp [h1, h2]
        have ht : ∀ j, A047324.P18030691189384801129.f1 j ≠ (((7 * (n / 4) + 6) : ℕ) : ℤ) :=
          hp_of_mod _ (Or.inr (Or.inr (Or.inr (by omega))))
        have hstep : Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * ((n + 1) / 4) + (if (n + 1) % 4 = 0 then 0 else if (n + 1) % 4 = 1 then 2 else if (n + 1) % 4 = 2 then 5 else 6)) =
            Nat.count (fun x => ∀ j, A047324.P18030691189384801129.f1 j ≠ (x : ℤ))
            (7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6)) + 1 := by
          rw [hMnext, hMn, show 7 * (n / 4 + 1) = (7 * (n / 4) + 6) + 1 by ring,
            Nat.count_succ, if_pos ht]
        rw [hstep, ih]
  intro n
  have ha_n : A047324.P18030691189384801129.a n =
      7 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 5 else 6) := by
    simp only [A047324.P18030691189384801129.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    conv_lhs => rw [← hcount n]
    first
      | exact Nat.nth_count (hpM n)
      | exact Nat.nth_count hinf (hpM n)
      | exact Nat.nth_count_of_infinite (hpM n)
      | exact Nat.nth_count_of_infinite hinf (hpM n)
  rw [ha_n]
  simp only [A047324, Nat.add_sub_cancel]
  exact (hC n).symm
