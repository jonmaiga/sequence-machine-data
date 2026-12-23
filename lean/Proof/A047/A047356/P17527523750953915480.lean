import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(2, n)]+comp[3*n]` -/
theorem A047356.P17527523750953915480.correct : A047356.P17527523750953915480.Spec := by
  classical
  have hf1 : ∀ j, P17527523750953915480.f1 j = Nat.lor 2 j := by
    intro j
    simp [P17527523750953915480.f1]
  have hf2 : ∀ j, P17527523750953915480.f2 j = 3 * j := by
    intro j
    simp [P17527523750953915480.f2]
  have hp1 : ∀ x : ℕ, (∀ j, P17527523750953915480.f1 j ≠ x) ↔
      x % 4 = 0 ∨ x % 4 = 1 := by
    intro x
    have hmod : Nat.testBit x 1 = Nat.testBit (x % 4) 1 := by
      have h := Nat.testBit_mod_two_pow x 2 1
      simpa using h.symm
    have htest : Nat.testBit x 1 = false ↔ x % 4 = 0 ∨ x % 4 = 1 := by
      rw [hmod]
      have hrx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hrx with hrx | hrx | hrx | hrx
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
    rw [← htest]
    constructor
    · intro h
      cases ht : Nat.testBit x 1 with
      | false => rfl
      | true =>
        exfalso
        apply h x
        rw [hf1]
        have h21 : Nat.testBit 2 1 = true := by decide
        apply Nat.eq_of_testBit_eq
        intro i
        show (2 ||| x).testBit i = x.testBit i
        rw [Nat.testBit_lor]
        by_cases hi : i = 1
        · subst hi
          simp [ht, h21]
        · have h2i : Nat.testBit 2 i = false := by
            have hh := Nat.testBit_two_pow_of_ne (n := 1) (m := i) (by omega)
            simpa using hh
          simp [h2i]
    · intro ht j hj
      rw [hf1] at hj
      have h21 : Nat.testBit 2 1 = true := by decide
      have h1 : Nat.testBit (Nat.lor 2 j) 1 = true := by
        show (2 ||| j).testBit 1 = true
        rw [Nat.testBit_lor]
        simp [h21]
      have h2 : Nat.testBit (Nat.lor 2 j) 1 = false := by
        rw [hj]
        exact ht
      rw [h1] at h2
      simp at h2
  have hp2 : ∀ x : ℕ, (∀ j, P17527523750953915480.f2 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      have he : P17527523750953915480.f2 (x / 3) = x := by
        rw [hf2]
        omega
      exact h (x / 3) he
    · intro hx j hj
      rw [hf2] at hj
      apply hx
      rw [← hj]
      omega
  have hcount1 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) m =
      2 * (m / 4) + min (m % 4) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17527523750953915480.f1 j ≠ m
      · rw [if_pos hm]
        have hm4 := (hp1 m).mp hm
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 2 ∨ m % 4 = 3 := by
          have hnot : ¬ (m % 4 = 0 ∨ m % 4 = 1) := by
            intro hh
            exact hm ((hp1 m).mpr hh)
          omega
        omega
  have hcount2 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P17527523750953915480.f2 j ≠ x) m =
      2 * (m / 3) + (m % 3 - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17527523750953915480.f2 j ≠ m
      · rw [if_pos hm]
        have hm3 : m % 3 ≠ 0 := (hp2 m).mp hm
        omega
      · rw [if_neg hm]
        have hm3 : m % 3 = 0 := by
          by_contra hne
          exact hm ((hp2 m).mpr hne)
        omega
  have hinf1 : {x : ℕ | ∀ j, P17527523750953915480.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    apply (hp1 _).mpr
    refine Or.inl ?_
    omega
  have hinf2 : {x : ℕ | ∀ j, P17527523750953915480.f2 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨3 * (a + 1) + 1, ?_, by omega⟩
    apply (hp2 _).mpr
    omega
  have hn1 : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) n =
      4 * (n / 2) + (n % 2) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf1 n
    have hc := Nat.count_nth_of_infinite hinf1 n
    rw [hcount1 (Nat.nth (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) n)] at hc
    have hmem4 := (hp1 _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) n) 4
    have h2 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) n) 2
    have h3 := Nat.div_add_mod n 2
    have h4 := Nat.div_add_mod n 4
    have hlt1 : Nat.nth (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) n % 4 < 4 :=
      Nat.mod_lt _ (by norm_num)
    have hlt2 : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases hmem4 with hm | hm
    · have hmin : min ((Nat.nth (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) n) % 4) 2 = 0 := by
        simp [hm]
      omega
    · have hmin : min ((Nat.nth (fun x => ∀ j, P17527523750953915480.f1 j ≠ x) n) % 4) 2 = 1 := by
        simp [hm]
      omega
  have hn2 : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P17527523750953915480.f2 j ≠ x) n =
      3 * (n / 2) + 1 + (n % 2) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf2 n
    have hc := Nat.count_nth_of_infinite hinf2 n
    rw [hcount2 (Nat.nth (fun x => ∀ j, P17527523750953915480.f2 j ≠ x) n)] at hc
    have hmem3 : (Nat.nth (fun x => ∀ j, P17527523750953915480.f2 j ≠ x) n) % 3 ≠ 0 :=
      (hp2 _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P17527523750953915480.f2 j ≠ x) n) 3
    have h3 := Nat.div_add_mod n 2
    omega
  have hrec : ∀ n, A047356.P11937709800670156664.a (n + 1) =
      7 * (((n + 1 : ℕ) : ℤ) + 1) - A047356.P11937709800670156664.a n - 10 := by
    intro n
    have hlen : ([1] : List ℤ).length ≤ n + 1 := by simp
    have h := SequenceMachineLib.rec_of_le ([1] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) hlen
    simpa [A047356.P11937709800670156664.a] using h
  have h0 : A047356.P11937709800670156664.a 0 = 1 := by
    have hlen0 : 0 < ([1] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([1] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10) hlen0
    simpa [A047356.P11937709800670156664.a] using h
  have hb_form : ∀ n, A047356.P11937709800670156664.a n =
      7 * ((n / 2 : ℕ) : ℤ) + 2 * ((n % 2 : ℕ) : ℤ) + 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · rw [hrec, ih]
        have e1 : (2 * k) / 2 = k := by omega
        have e2 : (2 * k) % 2 = 0 := by omega
        have e3 : (2 * k + 1) / 2 = k := by omega
        have e4 : (2 * k + 1) % 2 = 1 := by omega
        rw [e1, e2, e3, e4]
        push_cast
        ring
      · rw [hrec, ih]
        have e1 : (2 * k + 1) / 2 = k := by omega
        have e2 : (2 * k + 1) % 2 = 1 := by omega
        have e3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have e4 : (2 * k + 1 + 1) % 2 = 0 := by omega
        rw [e1, e2, e3, e4]
        push_cast
        ring
  intro n
  have ha : P17527523750953915480.a n =
      4 * (n / 2) + (n % 2) + (3 * (n / 2) + 1 + (n % 2)) := by
    simp only [P17527523750953915480.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn1 n, hn2 n]
  have hA : A047356 (n + 1) = A047356.P11937709800670156664.a n := by simp [A047356]
  rw [ha, hA, hb_form n]
  push_cast
  ring
