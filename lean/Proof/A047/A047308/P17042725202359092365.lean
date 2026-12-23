import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047307(n+1), A008589(n)]` -/
theorem A047308.P17042725202359092365.correct : A047308.P17042725202359092365.Spec := by
  intro n
  classical
  have hs0 : A047307.P8705197779479072649.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047307.P8705197779479072649.a] using h
  have hs1 : A047307.P8705197779479072649.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047307.P8705197779479072649.a] using h
  have hs2 : A047307.P8705197779479072649.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047307.P8705197779479072649.a] using h
  have hs3 : A047307.P8705197779479072649.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047307.P8705197779479072649.a] using h
  have hs4 : A047307.P8705197779479072649.a 4 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047307.P8705197779479072649.a] using h
  have hA : ∀ j : ℕ, A047307.P8705197779479072649.a j =
      (j : ℤ) + 3 * ((j / 4 : ℕ) : ℤ) + 3 := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih
    by_cases hj : j < 5
    · interval_cases j <;> norm_num [hs0, hs1, hs2, hs3, hs4]
    · have hj5 : 5 ≤ j := by omega
      have hlen : ([3, 4, 5, 6, 10] : List ℤ).length ≤ j := by
        show 5 ≤ j
        omega
      have hrec : A047307.P8705197779479072649.a j =
          A047307.P8705197779479072649.a (j - 1) +
          A047307.P8705197779479072649.a (j - 4) -
          A047307.P8705197779479072649.a (j - 5) := by
        have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 6, 10] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
        simp only [A047307.P8705197779479072649.a]
        rw [h]
        simp [show j - 1 < j by omega, show j - 4 < j by omega,
          show j - 5 < j by omega]
      rw [hrec, ih (j - 1) (by omega), ih (j - 4) (by omega),
        ih (j - 5) (by omega)]
      clear hs0 hs1 hs2 hs3 hs4 ih hlen hrec
      omega
  have hf1 : ∀ j : ℕ, A047308.P17042725202359092365.f1 j =
      (j : ℤ) + 3 * ((j / 4 : ℕ) : ℤ) + 3 := by
    intro j
    simp only [A047308.P17042725202359092365.f1, A047307,
      SequenceMachineLib.memo_apply]
    rw [show j + 1 - 1 = j by omega]
    exact hA j
  have hf2 : ∀ j : ℕ, A047308.P17042725202359092365.f2 j =
      7 * (j : ℤ) := by
    intro j
    simp only [A047308.P17042725202359092365.f2, A008589,
      A008589.P8963889148823201939.a, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ,
      ((∃ j, A047308.P17042725202359092365.f1 j = (x : ℤ)) ∨
        ∃ j, A047308.P17042725202359092365.f2 j = (x : ℤ)) ↔
        x % 7 ≠ 1 ∧ x % 7 ≠ 2 := by
    intro x
    constructor
    · intro hx
      rcases hx with (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [hf1] at hj
        have hjN : x = j + 3 * (j / 4) + 3 := by exact_mod_cast hj.symm
        clear hs0 hs1 hs2 hs3 hs4 hA hf1 hf2 hj
        constructor <;> omega
      · rw [hf2] at hj
        have hjN : x = 7 * j := by exact_mod_cast hj.symm
        clear hs0 hs1 hs2 hs3 hs4 hA hf1 hf2 hj
        constructor <;> omega
    · intro hx
      by_cases h0 : x % 7 = 0
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2]
        have hxeq : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + ((x % 7 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod x 7).symm
        clear hs0 hs1 hs2 hs3 hs4 hA hf1 hf2
        omega
      · left
        have hr3 : 3 ≤ x % 7 := by omega
        have hr6 : x % 7 ≤ 6 := by omega
        refine ⟨4 * (x / 7) + (x % 7 - 3), ?_⟩
        rw [hf1]
        have hjdiv : (4 * (x / 7) + (x % 7 - 3)) / 4 = x / 7 := by
          clear hs0 hs1 hs2 hs3 hs4 hA hf1 hf2
          omega
        rw [hjdiv]
        have hxeq : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + ((x % 7 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod x 7).symm
        clear hs0 hs1 hs2 hs3 hs4 hA hf1 hf2 h0
        omega
  have ha : A047308.P17042725202359092365.a n =
      Nat.nth (fun x : ℕ =>
        (∃ j, A047308.P17042725202359092365.f1 j = (x : ℤ)) ∨
          ∃ j, A047308.P17042725202359092365.f2 j = (x : ℤ)) n := by
    simp only [A047308.P17042725202359092365.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hcount_formula : ∀ y : ℕ,
      Nat.count (fun x : ℕ =>
        (∃ j, A047308.P17042725202359092365.f1 j = (x : ℤ)) ∨
          ∃ j, A047308.P17042725202359092365.f2 j = (x : ℤ)) y =
        y - ((y + 5) / 7 + (y + 4) / 7) := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
        rw [Nat.count_succ, ih]
        by_cases hbad : y % 7 = 1 ∨ y % 7 = 2
        · have hnot : ¬ ((∃ j,
              A047308.P17042725202359092365.f1 j = ((y : ℕ) : ℤ)) ∨
              ∃ j, A047308.P17042725202359092365.f2 j =
                ((y : ℕ) : ℤ)) := by
            intro hh
            have hconj := (hp_iff y).mp hh
            rcases hbad with h | h
            · exact hconj.1 h
            · exact hconj.2 h
          rw [if_neg hnot]
          clear hs0 hs1 hs2 hs3 hs4 hA hf1 hf2 hp_iff ha ih hnot
          omega
        · have hyes : (∃ j,
              A047308.P17042725202359092365.f1 j = ((y : ℕ) : ℤ)) ∨
              ∃ j, A047308.P17042725202359092365.f2 j =
                ((y : ℕ) : ℤ) :=
            (hp_iff y).mpr ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
          rw [if_pos hyes]
          clear hs0 hs1 hs2 hs3 hs4 hA hf1 hf2 hp_iff ha ih hyes
          omega
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s : ℕ, s < 5 ∧ n = 5 * q + s :=
    ⟨n / 5, n % 5, Nat.mod_lt n (by decide), (Nat.div_add_mod n 5).symm⟩
  set B : ℕ := if s = 0 then 7 * q else 7 * q + s + 2 with hBdef
  have hpv : (∃ j, A047308.P17042725202359092365.f1 j = (B : ℤ)) ∨
      ∃ j, A047308.P17042725202359092365.f2 j = (B : ℤ) :=
    (hp_iff B).mpr (by rw [hBdef]; split_ifs <;> omega)
  have hcountB : Nat.count (fun x : ℕ =>
        (∃ j, A047308.P17042725202359092365.f1 j = (x : ℤ)) ∨
          ∃ j, A047308.P17042725202359092365.f2 j = (x : ℤ)) B =
      5 * q + s := by
    rw [hcount_formula, hBdef]
    clear hpv hp_iff hf1 hf2 hA hs0 hs1 hs2 hs3 hs4 ha hcount_formula hBdef
    split_ifs <;> omega
  have hnth : Nat.nth (fun x : ℕ =>
        (∃ j, A047308.P17042725202359092365.f1 j = (x : ℤ)) ∨
          ∃ j, A047308.P17042725202359092365.f2 j = (x : ℤ))
        (5 * q + s) = B := by
    have h := Nat.nth_count (p := fun x : ℕ =>
        (∃ j, A047308.P17042725202359092365.f1 j = (x : ℤ)) ∨
          ∃ j, A047308.P17042725202359092365.f2 j = (x : ℤ)) hpv
    rw [hcountB] at h
    exact h
  have hceil : ⌈(((5 * q + s : ℕ) : ℚ) / 5)⌉ =
      if s = 0 then (q : ℤ) else (q : ℤ) + 1 := by
    by_cases hs0 : s = 0
    · rw [if_pos hs0]
      subst hs0
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    · rw [if_neg hs0, Int.ceil_eq_iff]
      have hspos : 0 < s := by omega
      have hsposQ : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hspos
      have hsltQ : (s : ℚ) < 5 := by exact_mod_cast hs
      constructor <;> push_cast <;> linarith
  have hRHS : A047308 (5 * q + s + 1) = (B : ℤ) := by
    simp only [A047308, A047308.P17500574212671478449.a,
      SequenceMachineLib.memo_apply]
    rw [show 5 * q + s + 1 - 1 = 5 * q + s by omega, hceil, hBdef]
    clear hpv hp_iff hf1 hf2 hA hs0 hs1 hs2 hs3 hs4 ha hcount_formula hnth
      hcountB hceil hBdef
    split_ifs <;> push_cast <;> omega
  rw [ha, hnth, hRHS]
