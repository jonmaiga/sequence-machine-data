import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[n²%7+n]-4]` -/
theorem A047372.P3776902936893709330.correct : A047372.P3776902936893709330.Spec := by
  classical
  have hf2 : ∀ j, P3776902936893709330.f2 j = j ^ 2 % 7 + j := by
    intro j
    simp [P3776902936893709330.f2]
  have hsq : ∀ j, j ^ 2 % 7 = ((j % 7) ^ 2) % 7 := by
    intro j
    exact Nat.pow_mod j 2 7
  have hp2 : ∀ x : ℕ, (∀ j, P3776902936893709330.f2 j ≠ x) ↔
      x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro h
      have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
          x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hx with hx | hx | hx | hx | hx | hx | hx
      · exfalso
        apply h x
        rw [hf2]
        have hs : x ^ 2 % 7 = 0 := by simp [hsq x, hx]
        rw [hs]
        simp
      · exact Or.inl hx
      · exfalso
        apply h (x - 1)
        rw [hf2]
        have hj : (x - 1) % 7 = 1 := by omega
        have hs : (x - 1) ^ 2 % 7 = 1 := by simp [hsq (x - 1), hj]
        rw [hs]
        omega
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
      · exfalso
        apply h (x - 2)
        rw [hf2]
        have hj : (x - 2) % 7 = 3 := by omega
        have hs : (x - 2) ^ 2 % 7 = 2 := by simp [hsq (x - 2), hj]
        rw [hs]
        omega
      · exfalso
        apply h (x - 4)
        rw [hf2]
        have hj : (x - 4) % 7 = 2 := by omega
        have hs : (x - 4) ^ 2 % 7 = 4 := by simp [hsq (x - 4), hj]
        rw [hs]
        omega
    · intro hx j hj
      rw [hf2] at hj
      have hs : j ^ 2 % 7 = ((j % 7) ^ 2) % 7 := hsq j
      have hj7 : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
      rcases hj7 with hj7 | hj7 | hj7 | hj7 | hj7 | hj7 | hj7
      · rw [hj7] at hs
        norm_num at hs
        rcases hx with hx | hx | hx <;> omega
      · rw [hj7] at hs
        norm_num at hs
        rcases hx with hx | hx | hx <;> omega
      · rw [hj7] at hs
        norm_num at hs
        rcases hx with hx | hx | hx <;> omega
      · rw [hj7] at hs
        norm_num at hs
        rcases hx with hx | hx | hx <;> omega
      · rw [hj7] at hs
        norm_num at hs
        rcases hx with hx | hx | hx <;> omega
      · rw [hj7] at hs
        norm_num at hs
        rcases hx with hx | hx | hx <;> omega
      · rw [hj7] at hs
        norm_num at hs
        rcases hx with hx | hx | hx <;> omega
  have hinf2 : {x : ℕ | ∀ j, P3776902936893709330.f2 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1) + 1, ?_, by omega⟩
    apply (hp2 _).mpr
    refine Or.inl ?_
    omega
  have hcount2 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) m =
      3 * (m / 7) + (if 1 < m % 7 then 1 else 0) +
      (if 3 < m % 7 then 1 else 0) + (if 4 < m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P3776902936893709330.f2 j ≠ m
      · rw [if_pos hm]
        have hmres := (hp2 m).mp hm
        rcases hmres with hmres | hmres | hmres <;> simp [hmres] <;> split_ifs <;> omega
      · rw [if_neg hm]
        have hm6 : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
            m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
        have hmres : m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
          rcases hm6 with h | h | h | h | h | h | h
          · exact Or.inl h
          · exfalso
            exact hm ((hp2 m).mpr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exfalso
            exact hm ((hp2 m).mpr (Or.inr (Or.inl h)))
          · exfalso
            exact hm ((hp2 m).mpr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rcases hmres with hmres | hmres | hmres | hmres <;> simp [hmres] <;> split_ifs <;> omega
  have hc0 : ∀ k, Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) (3 * k) =
      7 * k + 1 := by
    intro k
    generalize hm : Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) (3 * k) = m
    have hmem := Nat.nth_mem_of_infinite hinf2 (3 * k)
    rw [hm] at hmem
    have hres := (hp2 m).mp hmem
    have hc := Nat.count_nth_of_infinite hinf2 (3 * k)
    rw [hm, hcount2 m] at hc
    have hdm := Nat.div_add_mod m 7
    rcases hres with hres | hres | hres
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
  have hc1 : ∀ k, Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) (3 * k + 1) =
      7 * k + 3 := by
    intro k
    generalize hm : Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) (3 * k + 1) = m
    have hmem := Nat.nth_mem_of_infinite hinf2 (3 * k + 1)
    rw [hm] at hmem
    have hres := (hp2 m).mp hmem
    have hc := Nat.count_nth_of_infinite hinf2 (3 * k + 1)
    rw [hm, hcount2 m] at hc
    have hdm := Nat.div_add_mod m 7
    rcases hres with hres | hres | hres
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
  have hc2 : ∀ k, Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) (3 * k + 2) =
      7 * k + 4 := by
    intro k
    generalize hm : Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) (3 * k + 2) = m
    have hmem := Nat.nth_mem_of_infinite hinf2 (3 * k + 2)
    rw [hm] at hmem
    have hres := (hp2 m).mp hmem
    have hc := Nat.count_nth_of_infinite hinf2 (3 * k + 2)
    rw [hm, hcount2 m] at hc
    have hdm := Nat.div_add_mod m 7
    rcases hres with hres | hres | hres
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
  have hf1 : ∀ j, P3776902936893709330.f1 j =
      ((Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) j : ℕ) : ℤ) - 4 := by
    intro j
    simp [P3776902936893709330.f1, SequenceMachineLib.nth_eq]
  have hp1 : ∀ x : ℕ, (∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
    intro x
    constructor
    · intro h
      have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
          x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hx with hx | hx | hx | hx | hx | hx | hx
      · exfalso
        apply h (3 * (x / 7) + 2)
        rw [hf1]
        have hnat : Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x)
            (3 * (x / 7) + 2) = x + 4 := by
          rw [hc2 (x / 7)]
          omega
        rw [hnat]
        push_cast
        ring
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exfalso
        apply h (3 * (x / 7 + 1))
        rw [hf1]
        have hnat : Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x)
            (3 * (x / 7 + 1)) = x + 4 := by
          rw [hc0 (x / 7 + 1)]
          omega
        rw [hnat]
        push_cast
        ring
      · exact Or.inr (Or.inr (Or.inr hx))
      · exfalso
        apply h (3 * (x / 7 + 1) + 1)
        rw [hf1]
        have hnat : Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x)
            (3 * (x / 7 + 1) + 1) = x + 4 := by
          rw [hc1 (x / 7 + 1)]
          omega
        rw [hnat]
        push_cast
        ring
    · intro hx j hj
      rw [hf1] at hj
      have hnat : Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) j = x + 4 := by
        have h1 : ((Nat.nth (fun x => ∀ j, P3776902936893709330.f2 j ≠ x) j : ℕ) : ℤ) =
            (x : ℤ) + 4 := by omega
        exact_mod_cast h1
      have hmem := Nat.nth_mem_of_infinite hinf2 j
      have hres := (hp2 _).mp hmem
      rw [hnat] at hres
      rcases hx with hx | hx | hx | hx <;>
        rcases hres with hres | hres | hres <;> omega
  have hinf1 : {x : ℕ | ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1) + 1, ?_, by omega⟩
    apply (hp1 _).mpr
    refine Or.inl ?_
    omega
  have hcount1 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) m =
      4 * (m / 7) + (if 1 < m % 7 then 1 else 0) +
      (if 2 < m % 7 then 1 else 0) + (if 3 < m % 7 then 1 else 0) +
      (if 5 < m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P3776902936893709330.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hmres := (hp1 m).mp hm
        rcases hmres with hmres | hmres | hmres | hmres <;> simp [hmres] <;> split_ifs <;> omega
      · rw [if_neg hm]
        have hm6 : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
            m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
        have hmres : m % 7 = 0 ∨ m % 7 = 4 ∨ m % 7 = 6 := by
          rcases hm6 with h | h | h | h | h | h | h
          · exact Or.inl h
          · exfalso
            exact hm ((hp1 m).mpr (Or.inl h))
          · exfalso
            exact hm ((hp1 m).mpr (Or.inr (Or.inl h)))
          · exfalso
            exact hm ((hp1 m).mpr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inl h)
          · exfalso
            exact hm ((hp1 m).mpr (Or.inr (Or.inr (Or.inr h))))
          · exact Or.inr (Or.inr h)
        rcases hmres with hmres | hmres | hmres <;> simp [hmres] <;> split_ifs <;> omega
  have hd0 : ∀ k, Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k) =
      7 * k + 1 := by
    intro k
    generalize hm : Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k) = m
    have hmem := Nat.nth_mem_of_infinite hinf1 (4 * k)
    rw [hm] at hmem
    have hres := (hp1 m).mp hmem
    have hc := Nat.count_nth_of_infinite hinf1 (4 * k)
    rw [hm, hcount1 m] at hc
    have hdm := Nat.div_add_mod m 7
    rcases hres with hres | hres | hres | hres
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
  have hd1 : ∀ k, Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k + 1) =
      7 * k + 2 := by
    intro k
    generalize hm : Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k + 1) = m
    have hmem := Nat.nth_mem_of_infinite hinf1 (4 * k + 1)
    rw [hm] at hmem
    have hres := (hp1 m).mp hmem
    have hc := Nat.count_nth_of_infinite hinf1 (4 * k + 1)
    rw [hm, hcount1 m] at hc
    have hdm := Nat.div_add_mod m 7
    rcases hres with hres | hres | hres | hres
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
  have hd2 : ∀ k, Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k + 2) =
      7 * k + 3 := by
    intro k
    generalize hm : Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k + 2) = m
    have hmem := Nat.nth_mem_of_infinite hinf1 (4 * k + 2)
    rw [hm] at hmem
    have hres := (hp1 m).mp hmem
    have hc := Nat.count_nth_of_infinite hinf1 (4 * k + 2)
    rw [hm, hcount1 m] at hc
    have hdm := Nat.div_add_mod m 7
    rcases hres with hres | hres | hres | hres
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
  have hd3 : ∀ k, Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k + 3) =
      7 * k + 5 := by
    intro k
    generalize hm : Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) (4 * k + 3) = m
    have hmem := Nat.nth_mem_of_infinite hinf1 (4 * k + 3)
    rw [hm] at hmem
    have hres := (hp1 m).mp hmem
    have hc := Nat.count_nth_of_infinite hinf1 (4 * k + 3)
    rw [hm, hcount1 m] at hc
    have hdm := Nat.div_add_mod m 7
    rcases hres with hres | hres | hres | hres
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
    · rw [hres] at hc hdm
      split_ifs at hc <;> omega
  have key : ∀ n, ((Nat.nth (fun x => ∀ j, P3776902936893709330.f1 j ≠ (x : ℤ)) n : ℕ) : ℤ) =
      P3641374813680755785.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n
        · have hd := hd0 0
          simp at hd
          have hR : P3641374813680755785.a 0 = 1 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
            simpa [P3641374813680755785.a] using h
          simp [hd, hR]
        · have hd := hd1 0
          simp at hd
          have hR : P3641374813680755785.a 1 = 2 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
            simpa [P3641374813680755785.a] using h
          simp [hd, hR]
        · have hd := hd2 0
          simp at hd
          have hR : P3641374813680755785.a 2 = 3 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
            simpa [P3641374813680755785.a] using h
          simp [hd, hR]
        · have hd := hd3 0
          simp at hd
          have hR : P3641374813680755785.a 3 = 5 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
            simpa [P3641374813680755785.a] using h
          simp [hd, hR]
        · have hd := hd0 1
          simp at hd
          have hR : P3641374813680755785.a 4 = 8 := by
            have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
            simpa [P3641374813680755785.a] using h
          simp [hd, hR]
      · have hn5' : 5 ≤ n := by omega
        have hRrec : P3641374813680755785.a n =
            P3641374813680755785.a (n - 1) + P3641374813680755785.a (n - 4) -
            P3641374813680755785.a (n - 5) := by
          have hlen : ([1, 2, 3, 5, 8] : List ℤ).length ≤ n := by
            have h5 : ([1, 2, 3, 5, 8] : List ℤ).length = 5 := rfl
            rw [h5]
            omega
          have h := SequenceMachineLib.rec_of_le ([1, 2, 3, 5, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
          simp only [P3641374813680755785.a]
          rw [h]
          simp [show n - 1 < n by omega, show n - 4 < n by omega,
            show n - 5 < n by omega]
        rw [hRrec, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega),
          ← ih (n - 5) (by omega)]
        have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hn4 with hn4 | hn4 | hn4 | hn4
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
          have hkge : 2 ≤ k := by omega
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          have en1 : n - 1 = 4 * (k + 1) + 3 := by omega
          have en4 : n - 4 = 4 * (k + 1) := by omega
          have en5 : n - 5 = 4 * k + 3 := by omega
          have en : n = 4 * (k + 2) := by omega
          rw [en1, hd3 (k + 1), en4, hd0 (k + 1), en5, hd3 k, en, hd0 (k + 2)]
          push_cast
          ring
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
          have hkge : 1 ≤ k := by omega
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have en1 : n - 1 = 4 * (k + 1) := by omega
          have en4 : n - 4 = 4 * k + 1 := by omega
          have en5 : n - 5 = 4 * k := by omega
          have en : n = 4 * (k + 1) + 1 := by omega
          rw [en1, hd0 (k + 1), en4, hd1 k, en5, hd0 k, en, hd1 (k + 1)]
          push_cast
          ring
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
          have hkge : 1 ≤ k := by omega
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have en1 : n - 1 = 4 * (k + 1) + 1 := by omega
          have en4 : n - 4 = 4 * k + 2 := by omega
          have en5 : n - 5 = 4 * k + 1 := by omega
          have en : n = 4 * (k + 1) + 2 := by omega
          rw [en1, hd1 (k + 1), en4, hd2 k, en5, hd1 k, en, hd2 (k + 1)]
          push_cast
          ring
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
          have hkge : 1 ≤ k := by omega
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have en1 : n - 1 = 4 * (k + 1) + 2 := by omega
          have en4 : n - 4 = 4 * k + 3 := by omega
          have en5 : n - 5 = 4 * k + 2 := by omega
          have en : n = 4 * (k + 1) + 3 := by omega
          rw [en1, hd2 (k + 1), en4, hd3 k, en5, hd2 k, en, hd3 (k + 1)]
          push_cast
          ring
  intro n
  have hA : A047372 (n + 1) = P3641374813680755785.a n := by simp [A047372]
  simp only [P3776902936893709330.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq]
  rw [hA]
  exact key n
