import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*or(1, n)+n-3]` -/
theorem A047227.P17120423962003356097.correct : A047227.P17120423962003356097.Spec := by
  classical
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_lor]
    | succ i =>
      show ((1 : ℕ) ||| 2 * k).testBit (i + 1) = (2 * k + 1).testBit (i + 1)
      rw [Nat.testBit_lor]
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, h1, h2]
      simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_lor]
    | succ i =>
      show ((1 : ℕ) ||| 2 * k + 1).testBit (i + 1) = (2 * k + 1).testBit (i + 1)
      rw [Nat.testBit_lor]
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, h2]
      simp
  have hf_even : ∀ k : ℕ, P17120423962003356097.f1 (2 * k) = 6 * (k : ℤ) - 1 := by
    intro k
    simp only [P17120423962003356097.f1, SequenceMachineLib.memo_apply]
    rw [hlor_even k]
    push_cast
    ring
  have hf_odd : ∀ k : ℕ, P17120423962003356097.f1 (2 * k + 1) = 6 * (k : ℤ) := by
    intro k
    simp only [P17120423962003356097.f1, SequenceMachineLib.memo_apply]
    rw [hlor_odd k]
    push_cast
    ring
  have hp : ∀ x : ℕ, (∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 := by
    intro x
    constructor
    · intro h
      have hrx : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
        omega
      rcases hrx with hrx | hrx | hrx | hrx | hrx | hrx
      · exfalso
        apply h (2 * (x / 6) + 1)
        rw [hf_odd]
        push_cast
        omega
      · exact Or.inl hrx
      · exact Or.inr (Or.inl hrx)
      · exact Or.inr (Or.inr (Or.inl hrx))
      · exact Or.inr (Or.inr (Or.inr hrx))
      · exfalso
        apply h (2 * (x / 6 + 1))
        rw [hf_even]
        push_cast
        omega
    · intro hmod j hj
      obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · rw [hf_even] at hj
        push_cast at hj
        omega
      · rw [hf_odd] at hj
        push_cast at hj
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) m =
      4 * (m / 6) + min (m % 6 - 1) 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17120423962003356097.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hm6 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm6 : m % 6 = 0 ∨ m % 6 = 5 := by
          have hnot : ¬ (m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4) := by
            intro hh
            exact hm ((hp m).mpr hh)
          omega
        omega
  have hinf : {x : ℕ | ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * (a + 1) + 1, ?_, by omega⟩
    apply (hp _).mpr
    exact Or.inl (by omega)
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) n =
      6 * (n / 4) + 1 + n % 4 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) n)] at hc
    have hmem6 := (hp _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) n) 6
    have h2 := Nat.div_add_mod n 4
    rcases hmem6 with hm | hm | hm | hm
    · have hmin : min ((Nat.nth (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) n) % 6 - 1) 4 = 0 := by
        simp [hm]
      omega
    · have hmin : min ((Nat.nth (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) n) % 6 - 1) 4 = 1 := by
        simp [hm]
      omega
    · have hmin : min ((Nat.nth (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) n) % 6 - 1) 4 = 2 := by
        simp [hm]
      omega
    · have hmin : min ((Nat.nth (fun x => ∀ j, P17120423962003356097.f1 j ≠ (x : ℤ)) n) % 6 - 1) 4 = 3 := by
        simp [hm]
      omega
  have ha0 : A047227.P11666463329436393676.a 0 = 1 := by
    have hlt : (0 : ℕ) < ([(1 : ℤ), 2, 3, 4, 7] : List ℤ).length := by decide
    simp only [A047227.P11666463329436393676.a]
    simp [SequenceMachineLib.rec_of_lt _ _ hlt]
  have ha1 : A047227.P11666463329436393676.a 1 = 2 := by
    have hlt : (1 : ℕ) < ([(1 : ℤ), 2, 3, 4, 7] : List ℤ).length := by decide
    simp only [A047227.P11666463329436393676.a]
    simp [SequenceMachineLib.rec_of_lt _ _ hlt]
  have ha2 : A047227.P11666463329436393676.a 2 = 3 := by
    have hlt : (2 : ℕ) < ([(1 : ℤ), 2, 3, 4, 7] : List ℤ).length := by decide
    simp only [A047227.P11666463329436393676.a]
    simp [SequenceMachineLib.rec_of_lt _ _ hlt]
  have ha3 : A047227.P11666463329436393676.a 3 = 4 := by
    have hlt : (3 : ℕ) < ([(1 : ℤ), 2, 3, 4, 7] : List ℤ).length := by decide
    simp only [A047227.P11666463329436393676.a]
    simp [SequenceMachineLib.rec_of_lt _ _ hlt]
  have ha4 : A047227.P11666463329436393676.a 4 = 7 := by
    have hlt : (4 : ℕ) < ([(1 : ℤ), 2, 3, 4, 7] : List ℤ).length := by decide
    simp only [A047227.P11666463329436393676.a]
    simp [SequenceMachineLib.rec_of_lt _ _ hlt]
  have hS : ∀ n : ℕ, A047227.P11666463329436393676.a n =
      ((6 * (n / 4) + 1 + n % 4 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp only [ha0, ha1, ha2, ha3, ha4] <;> norm_num
      · have hn5 : 5 ≤ n := by omega
        have hrec : A047227.P11666463329436393676.a n =
            A047227.P11666463329436393676.a (n - 1) + A047227.P11666463329436393676.a (n - 4) -
              A047227.P11666463329436393676.a (n - 5) := by
          have hle : ([(1 : ℤ), 2, 3, 4, 7] : List ℤ).length ≤ n := by simpa using hn5
          simp only [A047227.P11666463329436393676.a]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
        rw [hrec, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        have hNat : (6 * ((n - 1) / 4) + 1 + (n - 1) % 4) + (6 * ((n - 4) / 4) + 1 + (n - 4) % 4) =
            (6 * (n / 4) + 1 + n % 4) + (6 * ((n - 5) / 4) + 1 + (n - 5) % 4) := by omega
        have hInt : ((6 * ((n - 1) / 4) + 1 + (n - 1) % 4 : ℕ) : ℤ) +
            ((6 * ((n - 4) / 4) + 1 + (n - 4) % 4 : ℕ) : ℤ) =
            ((6 * (n / 4) + 1 + n % 4 : ℕ) : ℤ) +
            ((6 * ((n - 5) / 4) + 1 + (n - 5) % 4 : ℕ) : ℤ) := by
          exact_mod_cast hNat
        linarith
  intro n
  have ha : P17120423962003356097.a n = 6 * (n / 4) + 1 + n % 4 := by
    simp only [P17120423962003356097.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hn_th n
  have hA : A047227 (n + 1) = A047227.P11666463329436393676.a n := by simp [A047227]
  rw [ha, hA, hS n]
