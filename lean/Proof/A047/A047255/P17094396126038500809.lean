import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(1, 3*n)-3]` -/
theorem A047255.P17094396126038500809.correct : A047255.P17094396126038500809.Spec := by
  classical
  have hlor_even : ∀ t : ℕ, Nat.lor 1 (2 * t) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ||| 2 * t).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hodd : Odd (2 * t + 1) := ⟨t, by ring⟩
      simp [hodd]
    | succ i =>
      have e1 : (2 * t) / 2 = t := by omega
      have e2 : (2 * t + 1) / 2 = t := by omega
      have e0 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, e1, e2, e0]
      simp
  have hlor_odd : ∀ t : ℕ, Nat.lor 1 (2 * t + 1) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ||| (2 * t + 1)).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hodd : Odd (2 * t + 1) := ⟨t, by ring⟩
      simp [hodd]
    | succ i =>
      have e2 : (2 * t + 1) / 2 = t := by omega
      have e0 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, e2, e0]
      simp
  have hf1_eq : ∀ j : ℕ, P17094396126038500809.f1 j =
      (Nat.lor 1 (3 * j) : ℤ) - 3 := by
    intro j
    simp [P17094396126038500809.f1]
  have hf1_even : ∀ t : ℕ, P17094396126038500809.f1 (2 * t) =
      6 * (t : ℤ) - 2 := by
    intro t
    rw [hf1_eq]
    have e : 3 * (2 * t) = 2 * (3 * t) := by ring
    rw [e, hlor_even (3 * t)]
    push_cast
    ring
  have hf1_odd : ∀ t : ℕ, P17094396126038500809.f1 (2 * t + 1) =
      6 * (t : ℤ) := by
    intro t
    rw [hf1_eq]
    have e : 3 * (2 * t + 1) = 2 * (3 * t + 1) + 1 := by ring
    rw [e, hlor_odd (3 * t + 1)]
    push_cast
    ring
  have hp : ∀ x : ℕ, (∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)) ↔
      x % 6 ≠ 0 ∧ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx0
        apply h (2 * (x / 6) + 1)
        rw [hf1_odd]
        have hxd : x = 6 * (x / 6) := by omega
        have hxdZ : (x : ℤ) = 6 * ((x / 6 : ℕ) : ℤ) := by exact_mod_cast hxd
        omega
      · intro hx4
        apply h (2 * ((x / 6) + 1))
        rw [hf1_even]
        have hxd : x = 6 * (x / 6) + 4 := by omega
        have hxdZ : (x : ℤ) = 6 * ((x / 6 : ℕ) : ℤ) + 4 := by exact_mod_cast hxd
        push_cast
        omega
    · intro hres j hj
      obtain ⟨hx0, hx4⟩ := hres
      have hpar : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hpar with hj2 | hj2
      · rw [hj2, hf1_even] at hj
        have hnat : x + 2 = 6 * (j / 2) := by omega
        apply hx4
        omega
      · rw [hj2, hf1_odd] at hj
        have hnat : x = 6 * (j / 2) := by omega
        apply hx0
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)) m =
      4 * (m / 6) + min ((m % 6) - 1) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17094396126038500809.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hne := (hp m).mp hm
        have hm6 : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 5 := by omega
        rcases hm6 with h | h | h | h <;> omega
      · rw [if_neg hm]
        have hm6 : m % 6 = 0 ∨ m % 6 = 4 := by
          by_contra hcon
          push_neg at hcon
          exact hm ((hp m).mpr hcon)
        rcases hm6 with h | h <;> omega
  have hinf : {x : ℕ | ∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * (a + 1) + 1, ?_, by omega⟩
    apply (hp _).mpr
    refine ⟨by omega, by omega⟩
  have hn_th : ∀ n : ℕ,
      Nat.nth (fun x => ∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)) n =
      6 * (n / 4) + 1 + (n % 4) + (n % 4) / 3 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount] at hc
    have hres := (hp _).mp hmem
    have hv6 : (Nat.nth (fun x => ∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)) n) % 6 = 1 ∨
        (Nat.nth (fun x => ∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)) n) % 6 = 2 ∨
        (Nat.nth (fun x => ∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)) n) % 6 = 3 ∨
        (Nat.nth (fun x => ∀ j, P17094396126038500809.f1 j ≠ (x : ℤ)) n) % 6 = 5 := by omega
    have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hv6 with hv | hv | hv | hv <;> rcases hn4 with hn | hn | hn | hn <;> rw [hn] <;> omega
  have hb_def : ∀ k : ℕ, A047255.P1071511240433996966.a k =
      SequenceMachineLib.rec [1, 2, 3, 5] (fun n a => a (n - 4) + 6) k :=
    fun k => rfl
  have hrec : ∀ n : ℕ, A047255.P1071511240433996966.a n =
      6 * (n / 4) + 1 + (n % 4) + (n % 4) / 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · have hn4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hn4 with rfl | rfl | rfl | rfl <;>
          simp [hb_def, SequenceMachineLib.rec_of_lt]
      · have hn4 : 4 ≤ n := by omega
        have hlen : [1, 2, 3, 5].length ≤ n := by simpa using hn4
        have hlt : n - 4 < n := by omega
        have step_eq : A047255.P1071511240433996966.a n =
            A047255.P1071511240433996966.a (n - 4) + 6 := by
          rw [hb_def, SequenceMachineLib.rec_of_le _ _ hlen]
          simp [hlt, hb_def]
        rw [step_eq, ih (n - 4) (by omega)]
        have hnmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
          have hlt4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
          omega
        rcases hnmod with h | h | h | h <;> omega
  intro n
  have ha : P17094396126038500809.a n =
      6 * (n / 4) + 1 + (n % 4) + (n % 4) / 3 := by
    simp only [P17094396126038500809.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hA : A047255 (n + 1) = (A047255.P1071511240433996966.a n : ℤ) := by
    simp [A047255]
  rw [ha, hA, hrec n]
